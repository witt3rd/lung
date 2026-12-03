import LungSpec.TelemetryEvent
import LungSpec.SortCore
import LungSpec.FlightRecord
import VbmJournalProofs.Witness
/-! # LungSpec.SinkLaws: the contracts of the evidence store and the telemetry sink, with reference models the conformance suites test against (decision 0070 amendment B, V1 to V9; 0054 principle 4)

Two PORTS (AGENTS.md invariant 3), each a contract in `spec/`, a reference model and a `Conforms` record of the laws any implementation must satisfy. The specification names no vendor, no cloud, no storage product, no machine and no person: an implementation is "a local file", "an object store" or "an analytical database"; decision 0070 names the products, this module names the ports.
**Nothing imports it** (the spec lands first; the adapters and their conformance suites are later items). Time is an input (`Nat` epoch milliseconds, only carried in events); exact arithmetic on `Nat`; no float, no randomness, no model. Every number that is a design choice (the buffer's capacity `cap`, a sink's `room`) is a parameter the caller supplies: there is no literal in a definition.

## 1. Evidence (the journal as evidence, amendment B)

The state is a chain of CHUNKS per run; a chunk is one line of `vbm-journal`'s hash chain (`lineOf`: an entry sealed onto the digest before it). The chain definitions and their theorems are the library's (`VbmJournal.verifyFrom`, `sealAll`, `headFrom`, `Params.Lawful`, `verifyFrom_sealAll`, `splitLine_lineOf`, `headFrom_snoc`): nothing is re-derived but the one thing the library does not say, WHERE a chain first fails (`firstBad`, tied to `verifyFrom` by `firstBad_none_iff` and to "first" by `firstBad_some`).
Operations (`EvidenceImpl`): `append run index entry` (the writer says where it believes the store is; the answer is `appended`, `already`, `conflict` or `gap`), `count`, `head`, `read run from n`, `verify run` (`intact count head` or `broken index`), and the two fault models the conformance suite needs: `crash` (a crash that lost an unacknowledged tail) and `tamper` (one chunk replaced).
`EvidenceConforms P I` is a RECORD OF PROPOSITIONS, each over every script of appends (`Script`), so it is stated once for all implementations; a conformance suite runs the same statements over a finite set of scripts (`sc3`, `scLost` below are the seed). The laws: `ordered`, `intact`, `chained`, `appendOnly` (`append_preserves_read`), `idempotent` (`append_idempotent`), `refused`, `conflicting`, `conflictKeeps`, `tamperEvident` (`tamper_names_first_bad`), `resumable` (`resume_continues`).
`ref_evidence_conforms` proves the reference model (a list of lines per run) conforms for every lawful `Params`; `witness_lawful` / `witness_evidence_conforms` show the hypothesis is met (the library's symbolic parameters), and the `decide +kernel` examples evaluate each law on the library's toy parameters.
What tamper evidence is, exactly (`tamper_cs`): a different chunk in place of chunk `i` makes `verify` name `i` (the replacement does not verify there) or `i + 1` (it verifies alone, but the next chunk was sealed on the old digest). If it was the LAST chunk, no later chunk can object: the chain verifies and ends at ANOTHER head. A chain alone cannot see a replaced or cut tail: the head, held somewhere the writer cannot rewrite (the queue database in amendment B), is what a reader compares. That is stated, not hidden.

## 2. Telemetry (typed events, at least once)

State: the delivered events per run. `deliver batch` takes events in any order with redeliveries and returns the CONFLICTS it refused; `delivered run` reads them back in `seq` order. `TelemetryConforms I` is a record of propositions over every sequence of batches: `idempotent` (`deliver_idempotent`), `sorted` (`delivered_sorted`: by `seq`, one run), `uniqueKeys`, `sound` (nothing invented), `kept` (a delivery never removes or replaces), `settled` (every offered event is delivered or reported as a conflict with a delivered one: `deliver_conflict` for the case), and `lossCounts`.
COUNTED LOSS (`loss_counts_drops`): `deliverUnder room env what` is the DROPPING variant: a sink that can take only `room` events of this batch keeps the first `room` and writes ONE loss event whose `count` is the number dropped. For a fresh batch of data events of one run, `measure` (data events delivered plus the sum of the `loss` counts delivered) grows by exactly the number offered, and a loss event is there exactly when something was dropped. `Fresh` says the batch is new (its keys distinct, none held, and the loss event's own key unused): a REDELIVERY is not a new offer, and is the idempotence law's business.
BACKPRESSURE (`offer`): total and non-blocking. A bounded buffer takes the event or drops it at once and COUNTS the drop (`OfferResult.dropped n`); `drain` hands the queued events and, when anything was dropped, the loss event with exactly that count. `offerAll_conserves`: queued plus dropped is offered. `offerAll_bounded`: the buffer never grows past `cap`. `offer_drain_measure`: the end-to-end count is exact.

## What is NOT proved or decided here (said, not hidden)

That an implementation's durability is real (a store that acknowledges a chunk and loses it is not conforming; the suite's `crash` is the test), that SHA-256 is collision free (the library's `Sha256.CollisionFree` hypothesis, `Params.Lawful.link_binds`), that a writer's `seq` has no gaps (a gap is `FlightRecord`'s report), that a sink's `room` or a buffer's `cap` is large enough (a design choice, the caller's), and ACCESS control to the journal (V3: the store's).
`dropping` is a model of "cannot deliver": WHICH events a real sink drops is its own business; the law is that they are counted, none silently. The batch is processed in the order given (first-come first-kept for a conflict), which is the reference model's choice: the law is only that a held event is never replaced.
`incubating: candidate vbm-sink-laws` (the evidence port is general: an append-only hash-chained store with a resume; the telemetry port needs only a dedupe key and an order key, not this product's `Event`). The registry (`docs/plan/70-components.md`) is not in this tree, so whether the family already has either was not checked. -/

open LungSpec.TelemetryEvent (Event Envelope Kind dedupeKey conflicts)
open VbmJournal (Params Entry Digest Bytes headFrom sealAll lineOf verifyFrom)

namespace LungSpec.SinkLaws

/-! ## 1. Checking a chain of stored lines, naming the FIRST bad one

`vbm-journal`'s `verifyFrom` answers "the whole chain verifies" or `none`. An evidence store must also say WHERE: `firstBad` is the same check, line by line, that returns the index of the first line that fails. `firstBad_none_iff` ties it to `verifyFrom`, and `firstBad_some` says what "first" means (the lines before it verify as a chain, the lines up to and including it do not). -/

/-- One stored line against the digest `prev` before it: the digest after it when it verifies (its digest is `link prev body` and its body decodes), `none` otherwise. It is the step of `verifyFrom`. -/
def lineOk (P : Params) (prev : Digest) (l : Bytes) : Option Digest :=
  match P.splitLine l with
  | none => none
  | some (d, body) =>
    if P.link prev body = d then
      match P.dec body with
      | none => none
      | some _ => some d
    else none

/-- The index (counted from `i`) of the first line that fails, or `none` when every line verifies. -/
def firstBad (P : Params) : Digest → Nat → List Bytes → Option Nat
  | _, _, [] => none
  | prev, i, l :: ls =>
    match lineOk P prev l with
    | none => some i
    | some d => firstBad P d (i + 1) ls

/-- The digest of the last line that splits (`prev` for no line): the chain's head as a store reads it off the last chunk. -/
def headOfLines (P : Params) : Digest → List Bytes → Digest
  | prev, [] => prev
  | prev, l :: ls => headOfLines P (match P.splitLine l with | some (d, _) => d | none => prev) ls

/-- A line that fails at its own place ends the chain: the whole chain fails. -/
theorem verifyFrom_cons_bad {P : Params} {prev : Digest} {l : Bytes} (ls : List Bytes) (h : lineOk P prev l = none) :
    verifyFrom P prev (l :: ls) = none := by
  unfold lineOk at h
  simp only [verifyFrom]
  cases hs : P.splitLine l with
  | none => rfl
  | some p =>
    obtain ⟨d, body⟩ := p
    simp only [hs] at h
    by_cases hd : P.link prev body = d
    · simp only [hd, ite_true] at h ⊢
      cases hde : P.dec body with
      | none => rfl
      | some e => simp [hde] at h
    · simp [hd]

/-- A line that verifies hands on the digest it names: the rest fails exactly when the chain after it fails. -/
theorem verifyFrom_cons_ok {P : Params} {prev d : Digest} {l : Bytes} (ls : List Bytes) (h : lineOk P prev l = some d) :
    verifyFrom P prev (l :: ls) = none ↔ verifyFrom P d ls = none := by
  unfold lineOk at h
  simp only [verifyFrom]
  cases hs : P.splitLine l with
  | none => simp [hs] at h
  | some p =>
    obtain ⟨d0, body⟩ := p
    simp only [hs] at h
    by_cases hd : P.link prev body = d0
    · simp only [hd, ite_true] at h ⊢
      cases hde : P.dec body with
      | none => simp [hde] at h
      | some e =>
        simp only [hde, Option.some.injEq] at h
        subst h
        cases hv : verifyFrom P d0 ls <;> simp
    · simp [hd] at h

/-- **`firstBad` is `verifyFrom`**: no line is bad exactly when the chain verifies. -/
theorem firstBad_none_iff (P : Params) : ∀ (ls : List Bytes) (prev : Digest) (i : Nat),
    firstBad P prev i ls = none ↔ verifyFrom P prev ls ≠ none
  | [], prev, i => by simp [firstBad, verifyFrom]
  | l :: ls, prev, i => by
    cases h : lineOk P prev l with
    | none => simp [firstBad, h, verifyFrom_cons_bad ls h]
    | some d =>
      have := verifyFrom_cons_ok ls h
      simp only [firstBad, h]
      rw [firstBad_none_iff P ls d (i + 1)]
      constructor
      · intro h1 h2; exact h1 (this.1 h2)
      · intro h1 h2; exact h1 (this.2 h2)

/-- **"First" means first**: when line `i + k` is named bad, the `k` lines before it verify as a chain and the chain with it does not. -/
theorem firstBad_some (P : Params) : ∀ (ls : List Bytes) (prev : Digest) (i j : Nat),
    firstBad P prev i ls = some j →
    ∃ k, j = i + k ∧ k < ls.length ∧ verifyFrom P prev (ls.take k) ≠ none ∧ verifyFrom P prev (ls.take (k + 1)) = none
  | [], prev, i, j, h => by simp [firstBad] at h
  | l :: ls, prev, i, j, h => by
    cases hl : lineOk P prev l with
    | none =>
      simp only [firstBad, hl, Option.some.injEq] at h
      subst h
      exact ⟨0, by simp, by simp, by simp [verifyFrom], by simpa using verifyFrom_cons_bad [] hl⟩
    | some d =>
      simp only [firstBad, hl] at h
      obtain ⟨k, hk1, hk2, hk3, hk4⟩ := firstBad_some P ls d (i + 1) j h
      refine ⟨k + 1, by omega, by simp; omega, ?_, ?_⟩
      · simp only [List.take_succ_cons]
        intro hc
        exact hk3 ((verifyFrom_cons_ok _ hl).1 hc)
      · simp only [List.take_succ_cons]
        exact (verifyFrom_cons_ok _ hl).2 hk4

/-! ## 2. The evidence port: the contract -/

/-- What an append said. `appended`: the chunk was new and is now the last. `already`: the SAME chunk was already stored at that index (an acknowledged retry: nothing changes). `conflict`: another chunk is stored at that index (refused, never overwritten). `gap`: the index is past the end (refused; the count says where the store is). -/
inductive AppendResult where
  | appended
  | already
  | conflict
  | gap (count : Nat)
  deriving DecidableEq, Repr

/-- What a verification said: the chain is intact (with the number of chunks and the head it ends at), or the FIRST chunk that fails, by index. -/
inductive VerifyResult where
  | intact (count : Nat) (head : Digest)
  | broken (index : Nat)
  deriving DecidableEq, Repr

/-- A script: the appends a writer made, each to one run, in order. -/
abbrev Script := List (String × Entry)

/-- The entries a script gave one run, in order. -/
def entriesOf (sc : Script) (r : String) : List Entry := (sc.filter fun x => x.1 = r).map (·.2)

/-- **The evidence port** (decision 0070 amendment B), as the operations any implementation offers (a local file, an object store): the state is the implementation's. A CHUNK is one line of the journal's hash chain (an entry sealed onto the head: `lineOf`); a store that keeps several lines per object is the same contract with the lines grouped.
`append s run index entry`: store the entry's chunk at `index` (the writer says where it believes the store is), `count`: chunks held, `head`: the digest the chain ends at (`genesis` for none), `read s run from n`: up to `n` stored chunks from `from`, `verify`: check the chain, `crash acked s`: the store after a crash that kept exactly the first `acked run` chunks of each run (the unacknowledged tail is lost), `tamper s run i chunk`: the store after chunk `i` was replaced by another (a fault or an attacker: the conformance suite's means of testing tamper evidence). -/
structure EvidenceImpl where
  State : Type
  empty : State
  append : State → String → Nat → Entry → State × AppendResult
  count : State → String → Nat
  head : State → String → Digest
  read : State → String → Nat → Nat → List Bytes
  verify : State → String → VerifyResult
  crash : (String → Nat) → State → State
  tamper : State → String → Nat → Bytes → State

/-- The store after a script: each entry appended at the end (the index is the count: a writer that has acknowledged all before it). -/
def EvidenceImpl.run (I : EvidenceImpl) : Script → I.State :=
  List.foldl (fun s x => (I.append s x.1 (I.count s x.1) x.2).1) I.empty

/-- The chunks a script acknowledged for one run. -/
def acked (sc : Script) (r : String) : Nat := (entriesOf sc r).length

/-- **What an implementation must satisfy** (a record of propositions, each over every script; `P` is the journal's parameters, lawful or not: the laws are about the chain `P` makes). The reference model proves them below (`ref_conforms`); a conformance suite runs the same statements over a finite set of scripts against the implementation (the `witness_*` scripts are its seed).
* `ordered`: after a script, a run holds exactly its entries sealed in order from `genesis`, and `head` and `count` say so.
* `intact`: that store verifies, ending at its head.
* `chained`: an append at the end succeeds, adds one chunk, the chunk is chained on the old head, and no other run changes its count.
* `appendOnly`: whatever an append does (even refused), a read of a range inside the old store is unchanged.
* `idempotent`: the same chunk at the same index again says `already` and changes nothing.
* `refused`: an append below the end that is not the same chunk, or past the end, changes nothing and says why (`conflict`, `gap`).
* `tamperEvident`: replacing one chunk by a different one makes `verify` name the replaced index or the next, or, for the last chunk, leaves a chain that verifies with another head: never silently the same.
* `resumable`: after a crash that lost an unacknowledged tail, count, head, reads and verification are those of the acknowledged part, and an append continues from there. -/
structure EvidenceConforms (P : Params) (I : EvidenceImpl) : Prop where
  ordered : ∀ sc r, I.count (I.run sc) r = acked sc r ∧ I.head (I.run sc) r = headFrom P P.genesis (entriesOf sc r) ∧
    I.read (I.run sc) r 0 (acked sc r) = sealAll P P.genesis (entriesOf sc r)
  intact : ∀ sc r, I.verify (I.run sc) r = .intact (acked sc r) (headFrom P P.genesis (entriesOf sc r))
  chained : ∀ sc r e, (I.append (I.run sc) r (acked sc r) e).2 = .appended ∧
    I.count (I.append (I.run sc) r (acked sc r) e).1 r = acked sc r + 1 ∧
    I.read (I.append (I.run sc) r (acked sc r) e).1 r (acked sc r) 1 = [lineOf P (I.head (I.run sc) r) e] ∧
    I.head (I.append (I.run sc) r (acked sc r) e).1 r = P.link (I.head (I.run sc) r) (P.enc e) ∧
    ∀ r', r' ≠ r → I.count (I.append (I.run sc) r (acked sc r) e).1 r' = I.count (I.run sc) r'
  appendOnly : ∀ sc r idx e r' a n, a + n ≤ I.count (I.run sc) r' →
    I.read (I.append (I.run sc) r idx e).1 r' a n = I.read (I.run sc) r' a n
  idempotent : ∀ sc r e, I.append (I.append (I.run sc) r (acked sc r) e).1 r (acked sc r) e = ((I.append (I.run sc) r (acked sc r) e).1, .already)
  refused : ∀ sc r idx e, acked sc r < idx → I.append (I.run sc) r idx e = (I.run sc, .gap (acked sc r))
  conflicting : ∀ sc r i e, i < acked sc r → (I.append (I.run sc) r i e).2 = .already ∨ (I.append (I.run sc) r i e).2 = .conflict
  conflictKeeps : ∀ sc r i e, i < acked sc r → (I.append (I.run sc) r i e).1 = I.run sc
  tamperEvident : ∀ sc r i l l', I.read (I.run sc) r i 1 = [l] → l' ≠ l →
    (∃ j, I.verify (I.tamper (I.run sc) r i l') r = .broken j ∧ (j = i ∨ j = i + 1)) ∨
    (i + 1 = acked sc r ∧ ∃ h, I.verify (I.tamper (I.run sc) r i l') r = .intact (acked sc r) h ∧ h ≠ I.head (I.run sc) r)
  resumable : ∀ sc1 sc2 r e,
    I.count (I.crash (acked sc1) (I.run (sc1 ++ sc2))) r = acked sc1 r ∧
    I.head (I.crash (acked sc1) (I.run (sc1 ++ sc2))) r = I.head (I.run sc1) r ∧
    I.verify (I.crash (acked sc1) (I.run (sc1 ++ sc2))) r = I.verify (I.run sc1) r ∧
    I.read (I.crash (acked sc1) (I.run (sc1 ++ sc2))) r 0 (acked sc1 r) = I.read (I.run sc1) r 0 (acked sc1 r) ∧
    (I.append (I.crash (acked sc1) (I.run (sc1 ++ sc2))) r (acked sc1 r) e).2 = .appended ∧
    I.verify (I.append (I.crash (acked sc1) (I.run (sc1 ++ sc2))) r (acked sc1 r) e).1 r =
      .intact (acked sc1 r + 1) (P.link (I.head (I.run sc1) r) (P.enc e))

/-! ## 3. The reference model of the evidence port -/

/-- The reference state: the stored lines (chunks) of each run. -/
abbrev RefState := String → List Bytes

/-- Replace one run's chunks. -/
def upd (s : RefState) (r : String) (v : List Bytes) : RefState := fun r' => if r' = r then v else s r'

/-- The reference port over the journal's parameters `P`: chunks are the chain's own lines. An append at the end seals the entry onto the head; at an index below the end it is `already` (the same chunk is stored there) or `conflict`; past the end it is a `gap`. -/
def refEvidence (P : Params) : EvidenceImpl where
  State := RefState
  empty := fun _ => []
  append s r idx e :=
    if idx = (s r).length then (upd s r (s r ++ [lineOf P (headOfLines P P.genesis (s r)) e]), .appended)
    else if idx < (s r).length then
      (s, if (s r)[idx]? = some (lineOf P (headOfLines P P.genesis ((s r).take idx)) e) then .already else .conflict)
    else (s, .gap (s r).length)
  count s r := (s r).length
  head s r := headOfLines P P.genesis (s r)
  read s r a n := ((s r).drop a).take n
  verify s r :=
    match firstBad P P.genesis 0 (s r) with
    | some j => .broken j
    | none => .intact (s r).length (headOfLines P P.genesis (s r))
  crash keep s := fun r => (s r).take (keep r)
  tamper s r i l := upd s r ((s r).set i l)

/-- The state whose run `r` holds the entries `es r`, sealed from `genesis`. -/
def cs (P : Params) (es : String → List Entry) : RefState := fun r => sealAll P P.genesis (es r)

/-- One run's entries replaced. -/
def updE (es : String → List Entry) (r : String) (v : List Entry) : String → List Entry := fun r' => if r' = r then v else es r'

theorem headOfLines_append {P : Params} (prev : Digest) (xs ys : List Bytes) :
    headOfLines P prev (xs ++ ys) = headOfLines P (headOfLines P prev xs) ys := by
  induction xs generalizing prev with
  | nil => rfl
  | cons x xs ih => simp [headOfLines, ih]

theorem take_sealAll {P : Params} (es : List Entry) : ∀ (prev : Digest) (i : Nat), (sealAll P prev es).take i = sealAll P prev (es.take i) := by
  induction es with
  | nil => intro prev i; simp [sealAll]
  | cons e es ih =>
    intro prev i
    cases i with
    | zero => simp [sealAll]
    | succ i => simp [sealAll, ih]

theorem getElem?_sealAll {P : Params} (es : List Entry) : ∀ (prev : Digest) (i : Nat),
    (sealAll P prev es)[i]? = (es[i]?).map fun e => lineOf P (headFrom P prev (es.take i)) e := by
  induction es with
  | nil => intro prev i; simp [sealAll]
  | cons e es ih =>
    intro prev i
    cases i with
    | zero => simp [sealAll, headFrom]
    | succ i => simp [sealAll, ih, headFrom]

theorem lineOk_some {P : Params} {prev d : Digest} {l : Bytes} (h : lineOk P prev l = some d) :
    ∃ b, P.splitLine l = some (d, b) ∧ P.link prev b = d := by
  unfold lineOk at h
  cases hs : P.splitLine l with
  | none => simp [hs] at h
  | some p =>
    obtain ⟨d0, body⟩ := p
    simp only [hs] at h
    by_cases hd : P.link prev body = d0
    · simp only [hd, ite_true] at h
      cases hde : P.dec body with
      | none => simp [hde] at h
      | some e => simp only [hde, Option.some.injEq] at h; subst h; exact ⟨body, rfl, hd⟩
    · simp [hd] at h

section Reference
variable {P : Params} (L : P.Lawful)
include L

theorem headOfLines_sealAll (es : List Entry) : ∀ prev, headOfLines P prev (sealAll P prev es) = headFrom P prev es := by
  induction es with
  | nil => intro prev; rfl
  | cons e es ih =>
    intro prev
    simp only [sealAll, headOfLines, VbmJournal.splitLine_lineOf L, headFrom]
    exact ih _

/-- Sealed lines of a prefix then anything: the check skips the prefix, one line each, and carries on from the prefix's head. -/
theorem firstBad_sealAll_append (pre : List Entry) : ∀ (prev : Digest) (j : Nat) (rest : List Bytes),
    firstBad P prev j (sealAll P prev pre ++ rest) = firstBad P (headFrom P prev pre) (j + pre.length) rest := by
  induction pre with
  | nil => intro prev j rest; simp [sealAll, headFrom]
  | cons e pre ih =>
    intro prev j rest
    have hok : lineOk P prev (lineOf P prev e) = some (P.link prev (P.enc e)) := by
      simp [lineOk, VbmJournal.splitLine_lineOf L, L.dec_enc]
    simp only [sealAll, List.cons_append, firstBad, hok, ih, headFrom, List.length_cons]
    congr 1; omega

theorem firstBad_sealAll (es : List Entry) : firstBad P P.genesis 0 (sealAll P P.genesis es) = none := by
  rw [firstBad_none_iff]
  simp [VbmJournal.verifyFrom_sealAll L]

theorem cs_snoc (es : String → List Entry) (r : String) (e : Entry) :
    upd (cs P es) r (cs P es r ++ [lineOf P (headOfLines P P.genesis (cs P es r)) e]) = cs P (updE es r (es r ++ [e])) := by
  funext r'
  by_cases h : r' = r
  · subst h
    simp [upd, cs, updE, VbmJournal.sealAll_append, sealAll, headOfLines_sealAll L]
  · simp [upd, cs, updE, h]

omit L in
theorem entriesOf_cons (r0 : String) (e0 : Entry) (sc : Script) (r : String) :
    entriesOf ((r0, e0) :: sc) r = (if r0 = r then [e0] else []) ++ entriesOf sc r := by
  by_cases h : r0 = r <;> simp [entriesOf, h]

omit L in
/-- An append at the end, in the reference model, seals the entry onto the head. -/
theorem ref_append_end (s : RefState) (r : String) (e : Entry) :
    (refEvidence P).append s r ((refEvidence P).count s r) e = (upd s r (s r ++ [lineOf P (headOfLines P P.genesis (s r)) e]), .appended) := by
  simp [refEvidence]

/-- The reference step of a script: one entry appended at the end of its run. -/
def refStep (P : Params) (s : RefState) (x : String × Entry) : RefState :=
  upd s x.1 (s x.1 ++ [lineOf P (headOfLines P P.genesis (s x.1)) x.2])

theorem ref_foldl (sc : Script) : ∀ es : String → List Entry,
    List.foldl (refStep P) (cs P es) sc = cs P (fun r => es r ++ entriesOf sc r) := by
  induction sc with
  | nil => intro es; funext r; simp [cs, entriesOf]
  | cons x sc ih =>
    intro es
    obtain ⟨r0, e0⟩ := x
    simp only [List.foldl_cons]
    have hstep : refStep P (cs P es) (r0, e0) = cs P (updE es r0 (es r0 ++ [e0])) := cs_snoc L es r0 e0
    rw [hstep, ih]
    funext r
    by_cases h : r = r0
    · subst h; simp [cs, updE, entriesOf_cons]
    · have h' : ¬ r0 = r := fun e => h e.symm
      simp [cs, updE, entriesOf_cons, h, h']

theorem ref_run (sc : Script) : (refEvidence P).run sc = cs P (entriesOf sc) := by
  have h1 : (refEvidence P).run sc = List.foldl (refStep P) (fun _ => []) sc := by
    unfold EvidenceImpl.run
    show List.foldl _ _ sc = List.foldl _ _ sc
    congr 1
    funext s x
    exact congrArg Prod.fst (ref_append_end (P := P) (s : RefState) x.1 x.2)
  rw [h1]
  have := ref_foldl L sc (fun _ => [])
  have h0 : cs P (fun _ => []) = (fun _ => []) := by funext r; simp [cs, sealAll]
  rw [h0] at this
  rw [this]
  funext r; simp [cs]


omit L in
theorem cs_count (es : String → List Entry) (r : String) : (refEvidence P).count (cs P es) r = (es r).length := by
  simp [refEvidence, cs, VbmJournal.sealAll_length]

theorem cs_head (es : String → List Entry) (r : String) : (refEvidence P).head (cs P es) r = headFrom P P.genesis (es r) := by
  simp [refEvidence, cs, headOfLines_sealAll L]

omit L in
theorem cs_read (es : String → List Entry) (r : String) (a n : Nat) :
    (refEvidence P).read (cs P es) r a n = ((sealAll P P.genesis (es r)).drop a).take n := rfl

theorem cs_verify (es : String → List Entry) (r : String) :
    (refEvidence P).verify (cs P es) r = .intact (es r).length (headFrom P P.genesis (es r)) := by
  simp [refEvidence, cs, firstBad_sealAll L, VbmJournal.sealAll_length, headOfLines_sealAll L]

/-- The append at the end of a run, as a state of the same form. -/
theorem ref_append_cs (es : String → List Entry) (r : String) (e : Entry) :
    (refEvidence P).append (cs P es) r (es r).length e = (cs P (updE es r (es r ++ [e])), .appended) := by
  have h := ref_append_end (P := P) (cs P es) r e
  have hc : (refEvidence P).count (cs P es) r = (es r).length := cs_count es r
  rw [hc] at h
  rw [h, cs_snoc L]

/-- **The crash loses exactly the unacknowledged tail**: the crashed store is the store of the acknowledged part. -/
theorem ref_crash (sc1 sc2 : Script) : (refEvidence P).crash (acked sc1) ((refEvidence P).run (sc1 ++ sc2)) = (refEvidence P).run sc1 := by
  rw [ref_run L, ref_run L]
  funext r
  simp only [refEvidence, cs]
  rw [take_sealAll]
  have : entriesOf (sc1 ++ sc2) r = entriesOf sc1 r ++ entriesOf sc2 r := by simp [entriesOf, List.filter_append]
  rw [this]
  simp [acked]

omit L in
theorem updE_same (es : String → List Entry) (r : String) (v : List Entry) : updE es r v r = v := by simp [updE]

omit L in
theorem updE_other (es : String → List Entry) (r r' : String) (v : List Entry) (h : r' ≠ r) : updE es r v r' = es r' := by simp [updE, h]


/-- A chunk replaced by a different one inside a sealed chain: the first bad index is the replaced chunk (it does not verify there) or the next one (it verifies on its own, but its digest is not the one the next chunk was sealed on), or, when it was the LAST chunk, the chain still verifies and ends at ANOTHER head. -/
theorem tamper_core (pre post : List Entry) (e : Entry) (l' : Bytes) (hne : l' ≠ lineOf P (headFrom P P.genesis pre) e) :
    (∃ j, firstBad P P.genesis 0 (sealAll P P.genesis pre ++ l' :: sealAll P (headFrom P P.genesis (pre ++ [e])) post) = some j ∧
      (j = pre.length ∨ j = pre.length + 1)) ∨
    (post = [] ∧ firstBad P P.genesis 0 (sealAll P P.genesis pre ++ l' :: sealAll P (headFrom P P.genesis (pre ++ [e])) post) = none ∧
      headOfLines P P.genesis (sealAll P P.genesis pre ++ l' :: sealAll P (headFrom P P.genesis (pre ++ [e])) post) ≠ headFrom P P.genesis (pre ++ [e] ++ post)) := by
  rw [firstBad_sealAll_append L]
  simp only [Nat.zero_add]
  cases hl : lineOk P (headFrom P P.genesis pre) l' with
  | none => left; exact ⟨_, by simp [firstBad, hl], Or.inl rfl⟩
  | some d =>
    obtain ⟨b, hs, hb⟩ := lineOk_some hl
    have hlne : d ≠ P.link (headFrom P P.genesis pre) (P.enc e) := by
      intro hd
      apply hne
      have hb2 : b = P.enc e := (L.link_binds _ _ _ _ (hb.trans hd)).2
      rw [L.split_inv _ _ _ hs, hd, hb2]; rfl
    cases post with
    | nil =>
      right
      refine ⟨rfl, by simp [firstBad, hl, sealAll], ?_⟩
      rw [headOfLines_append, headOfLines_sealAll L]
      simp only [headOfLines, hs, sealAll, List.append_nil, VbmJournal.headFrom_snoc]
      exact hlne
    | cons x post =>
      left
      refine ⟨_, ?_, Or.inr rfl⟩
      have hbad : lineOk P d (lineOf P (P.link (headFrom P P.genesis pre) (P.enc e)) x) = none := by
        simp only [lineOk, VbmJournal.splitLine_lineOf L]
        have : P.link d (P.enc x) ≠ P.link (P.link (headFrom P P.genesis pre) (P.enc e)) (P.enc x) :=
          fun h => hlne (L.link_binds _ _ _ _ h).1
        simp [this]
      simp only [sealAll, VbmJournal.headFrom_snoc, firstBad, hl, hbad]

omit L in
theorem set_sealAll (pre post : List Entry) (e : Entry) (l' : Bytes) (prev : Digest) :
    (sealAll P prev (pre ++ e :: post)).set pre.length l' =
      sealAll P prev pre ++ l' :: sealAll P (headFrom P prev (pre ++ [e])) post := by
  rw [VbmJournal.sealAll_append]
  have h1 : (sealAll P prev pre).length = pre.length := VbmJournal.sealAll_length _ _
  rw [List.set_append_right _ _ (by omega)]
  simp [h1, sealAll, VbmJournal.headFrom_snoc]

omit L in
/-- Appending never changes a read of a range inside what was stored (the reference model, over any state). -/
theorem ref_read_append (s : RefState) (r r' : String) (idx : Nat) (e : Entry) (a n : Nat) (h : a + n ≤ (s r').length) :
    (refEvidence P).read ((refEvidence P).append s r idx e).1 r' a n = (refEvidence P).read s r' a n := by
  simp only [refEvidence]
  split
  · simp only [upd]
    split
    · rename_i h1 h2
      subst h2
      rw [List.drop_append_of_le_length (by omega), List.take_append_of_le_length (by simp; omega)]
    · rfl
  · split <;> rfl

omit L in
theorem ref_idem (s : RefState) (r : String) (e : Entry) :
    (refEvidence P).append ((refEvidence P).append s r (s r).length e).1 r (s r).length e =
      (((refEvidence P).append s r (s r).length e).1, .already) := by
  simp [refEvidence, upd]

omit L in
theorem ref_gap (s : RefState) (r : String) (idx : Nat) (e : Entry) (h : (s r).length < idx) :
    (refEvidence P).append s r idx e = (s, .gap (s r).length) := by
  have h1 : idx ≠ (s r).length := by omega
  have h2 : ¬ idx < (s r).length := by omega
  simp [refEvidence, h1, h2]

omit L in
theorem ref_below (s : RefState) (r : String) (idx : Nat) (e : Entry) (h : idx < (s r).length) :
    (refEvidence P).append s r idx e = (s, if (s r)[idx]? = some (lineOf P (headOfLines P P.genesis ((s r).take idx)) e) then .already else .conflict) := by
  have h1 : idx ≠ (s r).length := by omega
  simp [refEvidence, h1, h]

/-- **A tampered sealed run**, in the reference model (the law `tamperEvident`). -/
theorem tamper_cs (es : String → List Entry) (r : String) (i : Nat) (l l' : Bytes)
    (hl : (refEvidence P).read (cs P es) r i 1 = [l]) (hne : l' ≠ l) :
    (∃ j, (refEvidence P).verify ((refEvidence P).tamper (cs P es) r i l') r = .broken j ∧ (j = i ∨ j = i + 1)) ∨
    (i + 1 = (es r).length ∧ ∃ h, (refEvidence P).verify ((refEvidence P).tamper (cs P es) r i l') r = .intact (es r).length h ∧
      h ≠ headFrom P P.genesis (es r)) := by
  have hi : i < (es r).length := by
    rcases Nat.lt_or_ge i (es r).length with hlt | hc
    · exact hlt
    · have : (sealAll P P.genesis (es r)).length ≤ i := by rw [VbmJournal.sealAll_length]; omega
      simp [cs_read, List.drop_eq_nil_of_le this] at hl
  obtain ⟨e, hE⟩ : ∃ e, (es r)[i]? = some e := ⟨(es r)[i], by simp [hi]⟩
  obtain ⟨pre, post, hsplit, hprel⟩ : ∃ pre post, es r = pre ++ e :: post ∧ pre.length = i := by
    obtain ⟨hlt, hge⟩ := List.getElem?_eq_some_iff.1 hE
    have h3 : (es r).drop i = e :: (es r).drop (i + 1) := by rw [List.drop_eq_getElem_cons hlt, hge]
    have h4 := List.take_append_drop i (es r)
    rw [h3] at h4
    exact ⟨(es r).take i, (es r).drop (i + 1), h4.symm, by simp; omega⟩
  have hlE : l = lineOf P (headFrom P P.genesis pre) e := by
    have h2 : (sealAll P P.genesis (es r))[i]? = some l := by
      have := hl
      simp only [cs_read] at this
      have hh : (sealAll P P.genesis (es r)).drop i = l :: ((sealAll P P.genesis (es r)).drop (i + 1)) := by
        cases hd : (sealAll P P.genesis (es r)).drop i with
        | nil => simp [hd] at this
        | cons a t =>
          simp [hd] at this
          subst this
          rw [← List.drop_drop]; simp [hd]
      have := congrArg (fun x => x[0]?) hh
      simpa [List.getElem?_drop] using this
    rw [getElem?_sealAll, hE, hsplit] at h2
    have h5 : (pre ++ e :: post).take i = pre := by rw [← hprel]; simp
    rw [h5] at h2
    simp at h2
    exact h2.symm
  have hne' : l' ≠ lineOf P (headFrom P P.genesis pre) e := hlE ▸ hne
  have hset : (cs P es r).set i l' = sealAll P P.genesis pre ++ l' :: sealAll P (headFrom P P.genesis (pre ++ [e])) post := by
    simp only [cs]
    rw [hsplit, ← hprel]
    exact set_sealAll pre post e l' P.genesis
  have hlen : (es r).length = pre.length + 1 + post.length := by
    rw [hsplit]; simp; omega
  have hv : (refEvidence P).verify ((refEvidence P).tamper (cs P es) r i l') r =
      match firstBad P P.genesis 0 ((cs P es r).set i l') with
      | some j => .broken j
      | none => .intact ((cs P es r).set i l').length (headOfLines P P.genesis ((cs P es r).set i l')) := by
    simp [refEvidence, upd]
  rw [hv, hset]
  rcases tamper_core L pre post e l' hne' with ⟨j, hj, hj2⟩ | ⟨hpost, hnone, hhead⟩
  · left
    refine ⟨j, by rw [hj], by omega⟩
  · right
    subst hpost
    simp only [List.length_nil] at hlen
    refine ⟨by omega, headOfLines P P.genesis (sealAll P P.genesis pre ++ l' :: sealAll P (headFrom P P.genesis (pre ++ [e])) []), ?_, ?_⟩
    · rw [hnone]
      simp only [List.length_append, List.length_cons, VbmJournal.sealAll_length, List.length_nil]
      congr 1; omega
    · rw [hsplit]
      simpa using hhead

omit L in
theorem ref_chained_read (s : RefState) (r : String) (e : Entry) :
    (refEvidence P).read ((refEvidence P).append s r (s r).length e).1 r (s r).length 1 = [lineOf P (headOfLines P P.genesis (s r)) e] := by
  simp [refEvidence, upd]

theorem ref_chained_head (s : RefState) (r : String) (e : Entry) :
    (refEvidence P).head ((refEvidence P).append s r (s r).length e).1 r = P.link (headOfLines P P.genesis (s r)) (P.enc e) := by
  simp [refEvidence, upd, headOfLines_append, headOfLines, VbmJournal.splitLine_lineOf L]

/-- **The reference model conforms** to every law of the evidence port. -/
theorem ref_evidence_conforms : EvidenceConforms P (refEvidence P) where
  ordered sc r := by
    rw [ref_run L]
    exact ⟨by simpa [acked] using cs_count (P := P) (entriesOf sc) r, cs_head L _ r, by simp only [cs_read, acked, List.drop_zero]; exact List.take_of_length_le (Nat.le_of_eq (VbmJournal.sealAll_length _ _))⟩
  intact sc r := by
    rw [ref_run L, cs_verify L]; rfl
  chained sc r e := by
    have hc : acked sc r = ((refEvidence P).run sc r).length := by
      rw [ref_run L]; simp [cs, acked, VbmJournal.sealAll_length]
    rw [hc]
    refine ⟨?_, ?_, ref_chained_read _ r e, ref_chained_head L _ r e, ?_⟩
    · simp [refEvidence]
    · simp [refEvidence, upd]
    · intro r' hr; simp [refEvidence, upd, hr]
  appendOnly sc r idx e r' a n h := ref_read_append _ r r' idx e a n h
  idempotent sc r e := by
    have hc : acked sc r = ((refEvidence P).run sc r).length := by
      rw [ref_run L]; simp [cs, acked, VbmJournal.sealAll_length]
    rw [hc]; exact ref_idem _ r e
  refused sc r idx e h := by
    have hc : acked sc r = ((refEvidence P).run sc r).length := by
      rw [ref_run L]; simp [cs, acked, VbmJournal.sealAll_length]
    rw [hc] at h ⊢
    exact ref_gap _ r idx e h
  conflicting sc r i e h := by
    have hc : acked sc r = ((refEvidence P).run sc r).length := by
      rw [ref_run L]; simp [cs, acked, VbmJournal.sealAll_length]
    rw [hc] at h
    rw [ref_below _ r i e h]
    by_cases hq : ((refEvidence P).run sc r)[i]? = some (lineOf P (headOfLines P P.genesis (((refEvidence P).run sc r).take i)) e) <;> simp [hq]
  conflictKeeps sc r i e h := by
    have hc : acked sc r = ((refEvidence P).run sc r).length := by
      rw [ref_run L]; simp [cs, acked, VbmJournal.sealAll_length]
    rw [hc] at h
    rw [ref_below _ r i e h]
  tamperEvident sc r i l l' hl hne := by
    rw [ref_run L] at hl ⊢
    have := tamper_cs L (entriesOf sc) r i l l' hl hne
    rw [cs_head L]
    simpa [acked] using this
  resumable sc1 sc2 r e := by
    rw [ref_crash L, ref_run L]
    have hc : acked sc1 r = (entriesOf sc1 r).length := rfl
    have h3 := ref_append_cs L (entriesOf sc1) r e
    rw [hc, h3]
    refine ⟨cs_count _ r, ?_, rfl, rfl, rfl, ?_⟩
    · rfl
    · rw [cs_verify L]
      simp [updE, VbmJournal.headFrom_snoc, cs_head L]

end Reference


/-! ## 4. The telemetry port: the contract

Delivery is AT LEAST ONCE: the same event may arrive many times, in any order, in batches. The identity of an event is its `dedupeKey` (run, `seq`) from `TelemetryEvent`. A sink keeps, per run, the events it has delivered; two events with one key are the same event (kept once) or a CONFLICT (the first is kept, the second is refused and REPORTED, never written over it). -/

/-- A refused event: the one the sink holds under the key, and the one offered with the same key and different content. -/
structure Conflict where
  held : Event
  offered : Event
  deriving DecidableEq, Repr

/-- The events of a list that carry a `loss` kind count for what they say; every other kind counts for nothing. -/
def lossCount (e : Event) : Nat :=
  match e.kind with
  | .loss c _ => c
  | _ => 0

/-- Is this event a counted-loss event? -/
def isLoss (e : Event) : Bool :=
  match e.kind with
  | .loss _ _ => true
  | _ => false

/-- The data events of a list: everything that is not a loss event. -/
def dataCount (l : List Event) : Nat := (l.filter fun e => !isLoss e).length

/-- The total the loss events of a list say they dropped. -/
def lossSum (l : List Event) : Nat := (l.map lossCount).sum

/-- The loss event for `n` dropped events: the caller supplies where it goes (`env`: its run, its `seq`, its time) and what was dropped (`what`, carried text). -/
def lossEvent (env : Envelope) (what : String) (n : Nat) : Event := ⟨env, .loss n what⟩

/-- What a producer's offer said: the event was taken into the buffer, or it was dropped, and the running count of events dropped since the last drain says how many (counted, never silent). -/
inductive OfferResult where
  | offered
  | dropped (count : Nat)
  deriving DecidableEq, Repr

/-- **The telemetry sink port**: the state is the implementation's. `deliver s batch`: take a batch (any order, redeliveries allowed) and report the conflicts; `delivered s run`: what the sink holds for a run, in `seq` order; `deliverUnder room env what s batch`: the DROPPING variant, a sink that can take only `room` events of this batch now (the rest it cannot deliver): it keeps the first `room`, drops the others, and writes ONE loss event at `env` whose count is the number dropped (none when nothing was dropped). -/
structure TelemetryImpl where
  State : Type
  empty : State
  deliver : State → List Event → State × List Conflict
  delivered : State → String → List Event
  deliverUnder : Nat → Envelope → String → State → List Event → State × List Conflict

/-- The sink after a sequence of batches. -/
def TelemetryImpl.runB (I : TelemetryImpl) : List (List Event) → I.State :=
  List.foldl (fun s b => (I.deliver s b).1) I.empty

/-- The keys of a list of events. -/
def keysOf (l : List Event) : List (String × Nat) := l.map dedupeKey

/-- **A fresh batch** for a sink holding `held`: no two events of the batch (nor the loss event at `le`) share a key, and none shares a key with a held event. The accounting law is stated for it (a redelivery is not a new offer). -/
def Fresh (held b : List Event) (le : Envelope) : Prop :=
  (keysOf b ++ [(le.run, le.seq)]).Nodup ∧ ∀ x ∈ held, dedupeKey x ∉ keysOf b ++ [(le.run, le.seq)]

/-- **What an implementation must satisfy** (propositions over every sequence of batches `bs`; the reference model proves them below, `ref_telemetry_conforms`; a conformance suite runs them over a finite set of sequences, `witness_*` is the seed).
* `idempotent`: delivering a batch a second time changes nothing that is delivered.
* `sorted`: what is delivered for a run is in `seq` order and holds events of that run only, whatever the arrival order.
* `uniqueKeys`: no key is delivered twice.
* `sound`: nothing is invented: a delivered event was in some batch.
* `kept`: a delivery never removes or replaces a delivered event.
* `settled`: every event of a batch is delivered or reported as a conflict with a delivered event (never lost, never overwritten).
* `lossCounts`: for a fresh batch of data events of one run, delivered by `deliverUnder`, the data events delivered plus the sum of the loss counts delivered grows by exactly the number offered; and a loss event exists exactly when something was dropped. -/
structure TelemetryConforms (I : TelemetryImpl) : Prop where
  idempotent : ∀ bs b r, I.delivered (I.deliver (I.deliver (I.runB bs) b).1 b).1 r = I.delivered (I.deliver (I.runB bs) b).1 r
  sorted : ∀ bs r, SortCore.Sorted FlightRecord.seqLe (I.delivered (I.runB bs) r) ∧ ∀ e ∈ I.delivered (I.runB bs) r, e.env.run = r
  uniqueKeys : ∀ bs r, (keysOf (I.delivered (I.runB bs) r)).Nodup
  sound : ∀ bs r e, e ∈ I.delivered (I.runB bs) r → ∃ b ∈ bs, e ∈ b
  kept : ∀ bs b r e, e ∈ I.delivered (I.runB bs) r → e ∈ I.delivered (I.deliver (I.runB bs) b).1 r
  settled : ∀ bs b e, e ∈ b →
    e ∈ I.delivered (I.deliver (I.runB bs) b).1 e.env.run ∨
    ∃ h, ⟨h, e⟩ ∈ (I.deliver (I.runB bs) b).2 ∧ h ∈ I.delivered (I.deliver (I.runB bs) b).1 e.env.run ∧ conflicts h e
  lossCounts : ∀ bs room le what b, (∀ e ∈ b, e.env.run = le.run ∧ isLoss e = false) →
    Fresh (I.delivered (I.runB bs) le.run) b le →
    (dataCount (I.delivered (I.deliverUnder room le what (I.runB bs) b).1 le.run) + lossSum (I.delivered (I.deliverUnder room le what (I.runB bs) b).1 le.run)
      = dataCount (I.delivered (I.runB bs) le.run) + lossSum (I.delivered (I.runB bs) le.run) + b.length) ∧
    ((∃ x ∈ I.delivered (I.deliverUnder room le what (I.runB bs) b).1 le.run, x = lossEvent le what (b.length - room)) ↔ room < b.length)

/-! ## 5. The reference model of the telemetry port -/

/-- One event offered to a state of delivered events: new key, appended; held key with the same event, nothing (a redelivery); held key with another event, a REPORTED conflict and the held event stays. -/
def step (s : List Event) (x : Event) : List Event × List Conflict :=
  match s.find? (fun h => decide (dedupeKey h = dedupeKey x)) with
  | none => (s ++ [x], [])
  | some h => if h = x then (s, []) else (s, [⟨h, x⟩])

/-- A batch, event by event, in the order given. -/
def deliverL (s : List Event) : List Event → List Event × List Conflict
  | [] => (s, [])
  | x :: xs =>
    let r1 := step s x
    let r2 := deliverL r1.1 xs
    (r2.1, r1.2 ++ r2.2)

/-- The events of one run, in `seq` order (core's merge sort through `SortCore`). -/
def runEvents (s : List Event) (r : String) : List Event :=
  SortCore.sortBy FlightRecord.seqLe (s.filter fun e => decide (e.env.run = r))

/-- **The reference telemetry sink**: the state is the list of delivered events. `deliverUnder room env what`: the first `room` events of the batch are delivered, the others are dropped, and ONE loss event (`lossEvent env what`) with the count of the dropped is delivered after them (none when nothing was dropped). -/
def refTelemetry : TelemetryImpl where
  State := List Event
  empty := []
  deliver := deliverL
  delivered := runEvents
  deliverUnder room env what s b :=
    let r1 := deliverL s (b.take room)
    if b.length ≤ room then r1
    else
      let r2 := deliverL r1.1 [lossEvent env what (b.length - room)]
      (r2.1, r1.2 ++ r2.2)

section RefTel

/-- The keys of a state are distinct. -/
def NodupKeys (s : List Event) : Prop := (keysOf s).Nodup

theorem step_sub (s : List Event) (x : Event) : ∀ e ∈ s, e ∈ (step s x).1 := by
  intro e he
  unfold step
  cases hf : s.find? (fun h => decide (dedupeKey h = dedupeKey x)) with
  | none => simp [he]
  | some h => by_cases hh : h = x <;> simp [hh, he]

theorem deliverL_sub (b : List Event) : ∀ (s : List Event), ∀ e ∈ s, e ∈ (deliverL s b).1 := by
  induction b with
  | nil => intro s e he; simpa [deliverL] using he
  | cons y ys ih => intro s e he; exact ih _ _ (step_sub s y e he)

theorem step_nodup (s : List Event) (x : Event) (h : NodupKeys s) : NodupKeys (step s x).1 := by
  unfold step
  cases hf : s.find? (fun h => decide (dedupeKey h = dedupeKey x)) with
  | none =>
    have hn : ∀ y ∈ s, dedupeKey y ≠ dedupeKey x := by
      intro y hy hk
      have := List.find?_eq_none.1 hf y hy
      simp [hk] at this
    simp only [NodupKeys, keysOf, List.map_append, List.map_cons, List.map_nil] at h ⊢
    rw [List.nodup_append]
    refine ⟨h, by simp, ?_⟩
    intro a ha b hb
    simp at hb
    subst hb
    obtain ⟨y, hy, rfl⟩ := List.mem_map.1 ha
    exact hn y hy
  | some h' => by_cases hh : h' = x <;> simpa [hh] using h

theorem deliverL_nodup (b : List Event) : ∀ (s : List Event), NodupKeys s → NodupKeys (deliverL s b).1 := by
  induction b with
  | nil => intro s h; simpa [deliverL] using h
  | cons y ys ih => intro s h; exact ih _ (step_nodup s y h)

/-- **Every offered event is accounted for**: afterwards a held event has its key, and it is that very event or a REPORTED conflict with it. -/
theorem deliverL_settled (b : List Event) : ∀ (s : List Event), ∀ x ∈ b, ∃ h ∈ (deliverL s b).1, dedupeKey h = dedupeKey x ∧
    (h = x ∨ (⟨h, x⟩ ∈ (deliverL s b).2 ∧ conflicts h x)) := by
  induction b with
  | nil => intro s x hx; simp at hx
  | cons y ys ih =>
    intro s x hx
    rcases List.mem_cons.1 hx with rfl | hx
    · cases hf : s.find? (fun h => decide (dedupeKey h = dedupeKey x)) with
      | none =>
        refine ⟨x, deliverL_sub ys _ x ?_, rfl, Or.inl rfl⟩
        simp [step, hf]
      | some h =>
        have hk : dedupeKey h = dedupeKey x := by simpa using List.find?_some hf
        by_cases hh : h = x
        · subst hh
          refine ⟨h, deliverL_sub ys _ h ?_, rfl, Or.inl rfl⟩
          simp [step, hf]
          exact List.mem_of_find?_eq_some hf
        · refine ⟨h, deliverL_sub ys _ h ?_, hk, Or.inr ⟨?_, hk, hh⟩⟩
          · simp [step, hf, hh]
            exact List.mem_of_find?_eq_some hf
          · simp [deliverL, step, hf, hh]
    · obtain ⟨h, hm, hk, hr⟩ := ih (step s y).1 x hx
      refine ⟨h, hm, hk, ?_⟩
      rcases hr with hr | ⟨hr1, hr2⟩
      · exact Or.inl hr
      · exact Or.inr ⟨by simp [deliverL, hr1], hr2⟩

/-- A batch whose keys are all held changes nothing. -/
theorem deliverL_noop (b : List Event) : ∀ (s : List Event), (∀ x ∈ b, dedupeKey x ∈ keysOf s) → (deliverL s b).1 = s := by
  induction b with
  | nil => intro s _; rfl
  | cons y ys ih =>
    intro s hb
    have hy := hb y (List.mem_cons_self ..)
    obtain ⟨h0, hh0, hk0⟩ := List.mem_map.1 hy
    have hex : (s.find? (fun h => decide (dedupeKey h = dedupeKey y))).isSome = true := by
      rw [List.find?_isSome]; exact ⟨h0, hh0, by simpa using hk0⟩
    cases hf : s.find? (fun h => decide (dedupeKey h = dedupeKey y)) with
    | none => simp [hf] at hex
    | some h =>
      have hs : (step s y).1 = s := by by_cases hh : h = y <;> simp [step, hf, hh]
      simp only [deliverL, hs]
      exact ih s fun x hx => hb x (List.mem_cons_of_mem _ hx)

/-- A batch of fresh, distinct keys is appended whole, with no conflict. -/
theorem deliverL_fresh (b : List Event) : ∀ (s : List Event), (keysOf b).Nodup → (∀ x ∈ s, dedupeKey x ∉ keysOf b) →
    deliverL s b = (s ++ b, []) := by
  induction b with
  | nil => intro s _ _; simp [deliverL]
  | cons y ys ih =>
    intro s hn hs
    have hnone : s.find? (fun h => decide (dedupeKey h = dedupeKey y)) = none := by
      rw [List.find?_eq_none]
      intro z hz hc
      have := hs z hz
      simp only [decide_eq_true_eq] at hc
      exact this (by simp [keysOf, hc])
    have hn' : (keysOf ys).Nodup ∧ dedupeKey y ∉ keysOf ys := by
      simp only [keysOf, List.map_cons, List.nodup_cons, List.mem_map] at hn ⊢
      exact ⟨hn.2, fun ⟨x, hx, hk⟩ => hn.1 ⟨x, hx, hk⟩⟩
    have h1 : (step s y) = (s ++ [y], []) := by simp [step, hnone]
    simp only [deliverL, h1]
    rw [ih (s ++ [y]) hn'.1]
    · simp
    · intro z hz
      rcases List.mem_append.1 hz with hz | hz
      · intro hm; exact hs z hz (by simp [keysOf] at hm ⊢; simp [hm])
      · simp at hz; subst hz; exact hn'.2

theorem deliverL_mem (b : List Event) : ∀ (s : List Event), ∀ e ∈ (deliverL s b).1, e ∈ s ∨ e ∈ b := by
  induction b with
  | nil => intro s e he; left; simpa [deliverL] using he
  | cons y ys ih =>
    intro s e he
    rcases ih (step s y).1 e he with h | h
    · have : e ∈ s ∨ e = y := by
        unfold step at h
        cases hf : s.find? (fun h => decide (dedupeKey h = dedupeKey y)) with
        | none => simp [hf] at h; exact h
        | some h' => by_cases hh : h' = y <;> simp [hf, hh] at h <;> exact Or.inl h
      rcases this with h | rfl
      · exact Or.inl h
      · exact Or.inr (List.mem_cons_self ..)
    · exact Or.inr (List.mem_cons_of_mem _ h)

theorem runB_eq (bs : List (List Event)) : refTelemetry.runB bs = List.foldl (fun s b => (deliverL s b).1) [] bs := rfl

theorem foldl_mem (bs : List (List Event)) : ∀ (s : List Event) (e : Event), e ∈ List.foldl (fun s b => (deliverL s b).1) s bs → e ∈ s ∨ ∃ b ∈ bs, e ∈ b := by
  induction bs with
  | nil => intro s e he; exact Or.inl he
  | cons b bs ih =>
    intro s e he
    rcases ih _ e he with h | ⟨b', hb', h⟩
    · rcases deliverL_mem b s e h with h | h
      · exact Or.inl h
      · exact Or.inr ⟨b, List.mem_cons_self .., h⟩
    · exact Or.inr ⟨b', List.mem_cons_of_mem _ hb', h⟩

theorem foldl_nodup (bs : List (List Event)) : ∀ (s : List Event), NodupKeys s → NodupKeys (List.foldl (fun s b => (deliverL s b).1) s bs) := by
  induction bs with
  | nil => intro s h; exact h
  | cons b bs ih => intro s h; exact ih _ (deliverL_nodup b s h)

theorem runB_nodup (bs : List (List Event)) : NodupKeys (refTelemetry.runB bs) := by
  rw [runB_eq]; exact foldl_nodup bs [] (by simp [NodupKeys, keysOf])

theorem mem_runEvents (s : List Event) (r : String) (e : Event) : e ∈ runEvents s r ↔ e ∈ s ∧ e.env.run = r := by
  simp [runEvents, SortCore.sortBy_mem]

theorem runEvents_perm (s : List Event) (r : String) : (runEvents s r).Perm (s.filter fun e => decide (e.env.run = r)) :=
  SortCore.sortBy_perm _ _

theorem runEvents_sorted (s : List Event) (r : String) : SortCore.Sorted FlightRecord.seqLe (runEvents s r) :=
  SortCore.sortBy_sorted FlightRecord.seqLe_totalPre _

theorem key_run {a b : Event} (h : dedupeKey a = dedupeKey b) : a.env.run = b.env.run := by
  simpa [dedupeKey] using congrArg Prod.fst h

/-- The measure of the loss law: data events delivered plus the loss counts delivered. -/
def measure (l : List Event) : Nat := dataCount l + lossSum l

theorem dataCount_append (a b : List Event) : dataCount (a ++ b) = dataCount a + dataCount b := by
  simp [dataCount, List.filter_append]

theorem lossSum_append (a b : List Event) : lossSum (a ++ b) = lossSum a + lossSum b := by
  simp [lossSum, List.sum_append]

theorem measure_append (a b : List Event) : measure (a ++ b) = measure a + measure b := by
  simp only [measure, dataCount_append, lossSum_append]; omega

theorem measure_perm {a b : List Event} (h : a.Perm b) : measure a = measure b := by
  unfold measure dataCount lossSum
  rw [(h.filter _).length_eq, ((h.map lossCount)).sum_nat]

theorem lossSum_zero (l : List Event) (h : ∀ e ∈ l, isLoss e = false) : lossSum l = 0 := by
  induction l with
  | nil => rfl
  | cons e es ih =>
    have h0 : lossCount e = 0 := by
      have := h e (List.mem_cons_self ..)
      unfold isLoss at this
      unfold lossCount
      cases hk : e.kind <;> simp [hk] at this ⊢
    have := ih (fun x hx => h x (List.mem_cons_of_mem _ hx))
    simp only [lossSum, List.map_cons, List.sum_cons] at this ⊢
    omega

theorem dataCount_all (l : List Event) (h : ∀ e ∈ l, isLoss e = false) : dataCount l = l.length := by
  unfold dataCount
  rw [List.filter_eq_self.2]
  intro e he; simp [h e he]

theorem measure_data (l : List Event) (h : ∀ e ∈ l, isLoss e = false) : measure l = l.length := by
  unfold measure
  rw [dataCount_all l h, lossSum_zero l h]; rfl

theorem measure_loss (le : Envelope) (what : String) (n : Nat) : measure [lossEvent le what n] = n := by
  simp [measure, dataCount, lossSum, lossEvent, isLoss, lossCount]

theorem measure_runEvents_append (s extra : List Event) (r : String) (h : ∀ e ∈ extra, e.env.run = r) :
    measure (runEvents (s ++ extra) r) = measure (runEvents s r) + measure extra := by
  rw [measure_perm (runEvents_perm _ _), measure_perm (runEvents_perm s r), List.filter_append, measure_append]
  congr 1
  rw [List.filter_eq_self.2 (fun e he => by simpa using h e he)]

theorem filter_isLoss_len (a b : List Event) (h : a.Perm b) : (a.filter isLoss).length = (b.filter isLoss).length :=
  (h.filter _).length_eq

theorem lossEvent_key (le : Envelope) (what : String) (n : Nat) : dedupeKey (lossEvent le what n) = (le.run, le.seq) := rfl

theorem lossEvent_isLoss (le : Envelope) (what : String) (n : Nat) : isLoss (lossEvent le what n) = true := rfl

theorem deliverUnder_state (room : Nat) (le : Envelope) (what : String) (s b : List Event) :
    (refTelemetry.deliverUnder room le what s b).1 =
      if b.length ≤ room then (deliverL s (b.take room)).1
      else (deliverL (deliverL s (b.take room)).1 [lossEvent le what (b.length - room)]).1 := by
  unfold TelemetryImpl.deliverUnder refTelemetry
  simp only []
  split <;> rfl

/-- **The reference model conforms** to every law of the telemetry port. -/
theorem ref_telemetry_conforms : TelemetryConforms refTelemetry where
  idempotent bs b r := by
    show runEvents (deliverL (deliverL (refTelemetry.runB bs) b).1 b).1 r = runEvents (deliverL (refTelemetry.runB bs) b).1 r
    rw [deliverL_noop b]
    intro x hx
    obtain ⟨h, hm, hk, _⟩ := deliverL_settled b (refTelemetry.runB bs) x hx
    exact List.mem_map.2 ⟨h, hm, hk⟩
  sorted bs r := ⟨runEvents_sorted _ r, fun e he => ((mem_runEvents _ r e).1 he).2⟩
  uniqueKeys bs r := by
    have h1 := runB_nodup bs
    have h2 : (keysOf (runEvents (refTelemetry.runB bs) r)).Perm (keysOf ((refTelemetry.runB bs).filter fun e => decide (e.env.run = r))) :=
      (runEvents_perm _ r).map dedupeKey
    exact h2.nodup_iff.2 (List.Nodup.sublist (List.Sublist.map _ (List.filter_sublist)) h1)
  sound bs r e he := by
    have := ((mem_runEvents _ r e).1 he).1
    rw [runB_eq] at this
    rcases foldl_mem bs [] e this with h | h
    · simp at h
    · exact h
  kept bs b r e he := by
    have he' : e ∈ runEvents (refTelemetry.runB bs) r := he
    have := (mem_runEvents _ _ _).1 he'
    exact (mem_runEvents _ _ _).2 ⟨deliverL_sub b _ e this.1, this.2⟩
  settled bs b e he := by
    obtain ⟨h, hm, hk, hr⟩ := deliverL_settled b (refTelemetry.runB bs) e he
    have hrun : h.env.run = e.env.run := key_run hk
    rcases hr with rfl | ⟨hc1, hc2⟩
    · left; exact (mem_runEvents _ _ _).2 ⟨hm, rfl⟩
    · right; exact ⟨h, hc1, (mem_runEvents _ _ _).2 ⟨hm, hrun⟩, hc2⟩
  lossCounts bs room le what b hb hf := by
    obtain ⟨S, hS⟩ : ∃ S : List Event, S = refTelemetry.runB bs := ⟨_, rfl⟩
    rw [← hS] at hf ⊢
    obtain ⟨hnd, hdis⟩ := hf
    have hkb : (keysOf b).Nodup := List.Nodup.sublist (List.sublist_append_left _ _) hnd
    have hlk : (le.run, le.seq) ∉ keysOf b := fun h => (List.nodup_append.1 hnd).2.2 _ h _ (List.mem_singleton_self _) rfl
    have hrunb : ∀ e ∈ b, e.env.run = le.run := fun e he => (hb e he).1
    have hdis' : ∀ x ∈ S, dedupeKey x ∉ keysOf b ++ [(le.run, le.seq)] := by
      intro x hx hk
      have hrun : x.env.run = le.run := by
        rcases List.mem_append.1 hk with hk | hk
        · obtain ⟨y, hy, hyk⟩ := List.mem_map.1 hk
          rw [← key_run hyk]; exact hrunb y hy
        · simp at hk; simpa [dedupeKey] using congrArg Prod.fst hk
      exact hdis x ((mem_runEvents _ _ _).2 ⟨hx, hrun⟩) hk
    have hdisb : ∀ x ∈ S, dedupeKey x ∉ keysOf (b.take room) := by
      intro x hx hk
      obtain ⟨y, hy, hyk⟩ := List.mem_map.1 hk
      exact hdis' x hx (List.mem_append_left _ (List.mem_map.2 ⟨y, List.mem_of_mem_take hy, hyk⟩))
    have hkt : (keysOf (b.take room)).Nodup := List.Nodup.sublist (List.Sublist.map _ (List.take_sublist _ _)) hkb
    have hs1 : deliverL (S) (b.take room) = (S ++ b.take room, []) :=
      deliverL_fresh _ _ hkt hdisb
    have htake : ∀ e ∈ b.take room, e.env.run = le.run := fun e he => hrunb e (List.mem_of_mem_take he)
    have htakeD : ∀ e ∈ b.take room, isLoss e = false := fun e he => (hb e (List.mem_of_mem_take he)).2
    have hmH : measure (runEvents (S ++ b.take room) le.run) = measure (runEvents (S) le.run) + (b.take room).length := by
      rw [measure_runEvents_append _ _ _ htake, measure_data _ htakeD]
    by_cases hle : b.length ≤ room
    · have hst : (refTelemetry.deliverUnder room le what (S) b).1 = S ++ b := by
        rw [deliverUnder_state]; simp only [hle, ↓reduceIte]; rw [hs1, List.take_of_length_le hle]
      show measure (runEvents (refTelemetry.deliverUnder room le what (S) b).1 le.run) = _ ∧ _
      rw [hst]
      have hm2 : measure (runEvents (S ++ b) le.run) = measure (runEvents (S) le.run) + b.length := by
        rw [measure_runEvents_append _ _ _ hrunb, measure_data _ (fun e he => (hb e he).2)]
      refine ⟨hm2, ?_⟩
      constructor
      · rintro ⟨x, hx, rfl⟩
        exfalso
        have := (mem_runEvents _ _ _).1 hx
        rcases List.mem_append.1 this.1 with h | h
        · exact hdis _ ((mem_runEvents _ _ _).2 ⟨h, this.2⟩) (by simp [lossEvent_key])
        · have := (hb _ h).2
          rw [lossEvent_isLoss] at this; exact absurd this (by simp)
      · intro h; omega
    · have hlt : room < b.length := by omega
      have hkl : (le.run, le.seq) ∉ keysOf (b.take room) := fun h =>
        hlk (by obtain ⟨y, hy, hyk⟩ := List.mem_map.1 h; exact List.mem_map.2 ⟨y, List.mem_of_mem_take hy, hyk⟩)
      have hs2 : deliverL (S ++ b.take room) [lossEvent le what (b.length - room)] =
          (S ++ b.take room ++ [lossEvent le what (b.length - room)], []) := by
        apply deliverL_fresh
        · simp [keysOf]
        · intro x hx hk
          simp only [keysOf, List.map_cons, List.map_nil, List.mem_singleton, lossEvent_key] at hk
          rcases List.mem_append.1 hx with hx | hx
          · exact hdis' x hx (by simp [hk])
          · exact hkl (by rw [← hk]; exact List.mem_map.2 ⟨x, hx, rfl⟩)
      have hst : (refTelemetry.deliverUnder room le what (S) b).1 =
          S ++ b.take room ++ [lossEvent le what (b.length - room)] := by
        rw [deliverUnder_state]; simp only [hle, ↓reduceIte]; rw [hs1]
        simp only []
        rw [hs2]
      show measure (runEvents (refTelemetry.deliverUnder room le what (S) b).1 le.run) = _ ∧ _
      rw [hst]
      have hrl : ∀ e ∈ b.take room ++ [lossEvent le what (b.length - room)], e.env.run = le.run := by
        intro e he
        rcases List.mem_append.1 he with h | h
        · exact htake e h
        · simp at h; subst h; rfl
      have hm2 : measure (runEvents (S ++ b.take room ++ [lossEvent le what (b.length - room)]) le.run) =
          measure (runEvents (S) le.run) + b.length := by
        rw [List.append_assoc, measure_runEvents_append _ _ _ hrl, measure_append, measure_data _ htakeD, measure_loss]
        simp only [List.length_take]
        omega
      refine ⟨hm2, ?_⟩
      constructor
      · intro _; exact hlt
      · intro _
        refine ⟨lossEvent le what (b.length - room), (mem_runEvents _ _ _).2 ⟨by simp, rfl⟩, rfl⟩

end RefTel

/-! ## 6. The telemetry laws, named -/

/-- **At least once, idempotent**: delivering a batch a second time changes the state not at all (and so what is delivered). -/
theorem deliver_idempotent (s : List Event) (b : List Event) : (deliverL (deliverL s b).1 b).1 = (deliverL s b).1 := by
  apply deliverL_noop
  intro x hx
  obtain ⟨h, hm, hk, _⟩ := deliverL_settled b s x hx
  exact List.mem_map.2 ⟨h, hm, hk⟩

/-- **Order per run**: what is delivered for a run is in `seq` order, whatever order the batches arrived in. -/
theorem delivered_sorted (s : List Event) (r : String) : SortCore.Sorted FlightRecord.seqLe (runEvents s r) := runEvents_sorted s r

/-- **A conflict is refused and reported, never overwritten**: an event with a held key and different content leaves the state as it was and comes back as the conflict (held first). -/
theorem nodup_map_inj {α β : Type} (f : α → β) : ∀ (l : List α), (l.map f).Nodup → ∀ a ∈ l, ∀ b ∈ l, f a = f b → a = b
  | [], _, a, ha, _, _, _ => by simp at ha
  | x :: xs, h, a, ha, b, hb, e => by
    simp only [List.map_cons, List.nodup_cons, List.mem_map] at h
    rcases List.mem_cons.1 ha with rfl | ha' <;> rcases List.mem_cons.1 hb with rfl | hb'
    · rfl
    · exact absurd ⟨b, hb', e.symm⟩ h.1
    · exact absurd ⟨a, ha', e⟩ h.1
    · exact nodup_map_inj f xs h.2 a ha' b hb' e

theorem deliver_conflict (s : List Event) (h x : Event) (hs : NodupKeys s) (hh : h ∈ s) (hc : conflicts h x) :
    deliverL s [x] = (s, [⟨h, x⟩]) := by
  have hex : (s.find? (fun y => decide (dedupeKey y = dedupeKey x))).isSome = true := by
    rw [List.find?_isSome]; exact ⟨h, hh, by simpa using hc.1⟩
  cases hf : s.find? (fun y => decide (dedupeKey y = dedupeKey x)) with
  | none => simp [hf] at hex
  | some h' =>
    have hk' : dedupeKey h' = dedupeKey x := by simpa using List.find?_some hf
    have hmem : h' ∈ s := List.mem_of_find?_eq_some hf
    have heq : h' = h := by
      have hnd : (keysOf s).Nodup := hs
      unfold keysOf at hnd
      exact nodup_map_inj dedupeKey s hnd h' hmem h hh (hk'.trans hc.1.symm)
    subst heq
    have hne : h' ≠ x := hc.2
    simp [deliverL, step, hf, hne]

/-- **Counted loss** (`loss_counts_drops`): into an EMPTY sink, a fresh batch of data events of one run, delivered while the sink can take only `room` of them, delivers `min room n` data events and ONE loss event of count `n - room` when `room < n`: the data events delivered plus the sum of the loss counts is the number offered. -/
theorem loss_counts_drops (room : Nat) (le : Envelope) (what : String) (b : List Event)
    (hb : ∀ e ∈ b, e.env.run = le.run ∧ isLoss e = false) (hf : Fresh [] b le) :
    measure (refTelemetry.delivered (refTelemetry.deliverUnder room le what [] b).1 le.run) = b.length := by
  have := (ref_telemetry_conforms.lossCounts [] room le what b hb (by simpa [TelemetryImpl.runB, refTelemetry, runEvents, SortCore.sortBy] using hf)).1
  simpa [measure, TelemetryImpl.runB, refTelemetry, runEvents, SortCore.sortBy, dataCount, lossSum] using this

/-! ## 7. Backpressure: an offer never blocks the producer

The producer hands an event to a bounded buffer (`cap` is the caller's number: it is a design choice, never a literal here). `offer` is a TOTAL function: it returns at once, `offered` when the event was taken, or `dropped n` when the buffer was full, with `n` the running count of events dropped since the last drain: a drop is counted at the moment it happens. `drain` hands the buffered events to the sink and, when anything was dropped, the loss event with exactly that count; it resets the count. -/

/-- The producer's buffer: the events waiting and the count dropped since the last drain. -/
structure Buffer where
  held : List Event
  dropped : Nat
  deriving DecidableEq, Repr

/-- The empty buffer. -/
def Buffer.empty : Buffer := ⟨[], 0⟩

/-- **Offer**: total and non-blocking. Room: the event is queued. No room: it is dropped and COUNTED. -/
def offer (cap : Nat) (bf : Buffer) (e : Event) : Buffer × OfferResult :=
  if bf.held.length < cap then (⟨bf.held ++ [e], bf.dropped⟩, .offered)
  else (⟨bf.held, bf.dropped + 1⟩, .dropped (bf.dropped + 1))

/-- Offer a list of events in order. -/
def offerAll (cap : Nat) : Buffer → List Event → Buffer
  | bf, [] => bf
  | bf, e :: es => offerAll cap (offer cap bf e).1 es

/-- **Drain**: the events to deliver, then the loss event for what was dropped (none when nothing was), and the empty buffer. The caller supplies where the loss event goes (`env`, `what`). -/
def drain (env : Envelope) (what : String) (bf : Buffer) : List Event × Buffer :=
  (bf.held ++ (if bf.dropped = 0 then [] else [lossEvent env what bf.dropped]), Buffer.empty)

/-- Offers conserve events: what is queued plus what is counted dropped is what was offered (nothing vanishes silently). -/
theorem offerAll_conserves (cap : Nat) (es : List Event) : ∀ bf : Buffer,
    (offerAll cap bf es).held.length + (offerAll cap bf es).dropped = bf.held.length + bf.dropped + es.length := by
  induction es with
  | nil => intro bf; simp [offerAll]
  | cons e es ih =>
    intro bf
    simp only [offerAll, List.length_cons]
    rw [ih]
    unfold offer
    split <;> simp <;> omega

/-- The buffer never holds more than `cap` (when it started within it): a full buffer drops, it does not grow, and it does not wait. -/
theorem offerAll_bounded (cap : Nat) (es : List Event) : ∀ bf : Buffer, bf.held.length ≤ cap → (offerAll cap bf es).held.length ≤ cap := by
  induction es with
  | nil => intro bf h; simpa [offerAll] using h
  | cons e es ih =>
    intro bf h
    simp only [offerAll]
    apply ih
    unfold offer
    split
    · simp; omega
    · exact h

/-- Whether an offer is dropped is decided by the buffer alone (no waiting on the sink): an offer to a full buffer is `dropped` with the count one higher. -/
theorem offer_full (cap : Nat) (bf : Buffer) (e : Event) (h : cap ≤ bf.held.length) :
    offer cap bf e = (⟨bf.held, bf.dropped + 1⟩, .dropped (bf.dropped + 1)) := by
  simp [offer, Nat.not_lt.2 h]

theorem offer_room (cap : Nat) (bf : Buffer) (e : Event) (h : bf.held.length < cap) :
    offer cap bf e = (⟨bf.held ++ [e], bf.dropped⟩, .offered) := by
  simp [offer, h]

/-- **The loss event carries exactly the count dropped**: draining a buffer delivers its queued events and, when `dropped > 0`, one loss event whose count is `dropped`; with nothing dropped there is none. -/
theorem drain_loss (env : Envelope) (what : String) (bf : Buffer) :
    (drain env what bf).1 = bf.held ++ (if bf.dropped = 0 then [] else [lossEvent env what bf.dropped]) ∧ (drain env what bf).2 = Buffer.empty := ⟨rfl, rfl⟩

/-- The measure of a drained buffer is the number offered: events queued plus the dropped count. -/
theorem drain_measure (env : Envelope) (what : String) (bf : Buffer) (h : ∀ e ∈ bf.held, isLoss e = false) :
    measure (drain env what bf).1 = bf.held.length + bf.dropped := by
  unfold drain
  simp only []
  by_cases hd : bf.dropped = 0
  · simp [hd, measure_data _ h]
  · simp only [hd, ite_false, measure_append, measure_data _ h, measure_loss]

/-- The whole path: offering `es` (data events) to an empty buffer of size `cap` then draining gives a measure equal to the number offered, a bounded buffer and a producer that never waited. -/
theorem offer_drain_measure (cap : Nat) (env : Envelope) (what : String) (es : List Event) (h : ∀ e ∈ es, isLoss e = false) :
    measure (drain env what (offerAll cap Buffer.empty es)).1 = es.length := by
  have hall : ∀ (es : List Event) (bf : Buffer), (∀ e ∈ bf.held, isLoss e = false) → (∀ e ∈ es, isLoss e = false) → ∀ e ∈ (offerAll cap bf es).held, isLoss e = false := by
    intro es
    induction es with
    | nil => intro bf h1 _; simpa [offerAll] using h1
    | cons y ys ih =>
      intro bf h1 h2
      simp only [offerAll]
      apply ih
      · unfold offer
        split
        · intro e he
          rcases List.mem_append.1 he with he | he
          · exact h1 e he
          · simp at he; subst he; exact h2 _ (List.mem_cons_self ..)
        · exact h1
      · exact fun e he => h2 e (List.mem_cons_of_mem _ he)
  rw [drain_measure env what _ (hall es Buffer.empty (by simp [Buffer.empty]) h)]
  have := offerAll_conserves cap es Buffer.empty
  simpa [Buffer.empty] using this

/-! ## 8. The laws by their names, and a witness for each

The law statements hold for every lawful `Params` (`ref_evidence_conforms`); `witness_lawful` shows the hypothesis CAN be met (the library's symbolic parameters), and the evaluated witnesses run a concrete script on the library's toy parameters (their digest is not collision resistant: they show what the operations compute, the theorems say why it holds for a binding digest). -/

section EvidenceNamed
variable {P : Params} (L : P.Lawful)
include L

/-- **Append-only** (`append_preserves_read`): after any append, even a refused one, a read of a range inside what was stored is unchanged. -/
theorem append_preserves_read (sc : Script) (r : String) (idx : Nat) (e : Entry) (r' : String) (a n : Nat)
    (h : a + n ≤ (refEvidence P).count ((refEvidence P).run sc) r') :
    (refEvidence P).read ((refEvidence P).append ((refEvidence P).run sc) r idx e).1 r' a n = (refEvidence P).read ((refEvidence P).run sc) r' a n :=
  (ref_evidence_conforms L).appendOnly sc r idx e r' a n h

/-- **Idempotent on a repeated acknowledged chunk**: the same chunk at the same index again is `already` and changes nothing. -/
theorem append_idempotent (sc : Script) (r : String) (e : Entry) :
    (refEvidence P).append ((refEvidence P).append ((refEvidence P).run sc) r (acked sc r) e).1 r (acked sc r) e =
      (((refEvidence P).append ((refEvidence P).run sc) r (acked sc r) e).1, .already) :=
  (ref_evidence_conforms L).idempotent sc r e

/-- **Tamper evident**: a different chunk in place of one stored names the replaced index or the next as the first bad one (or, for the last chunk, the chain ends at another head). -/
theorem tamper_names_first_bad (sc : Script) (r : String) (i : Nat) (l l' : Bytes)
    (hl : (refEvidence P).read ((refEvidence P).run sc) r i 1 = [l]) (hne : l' ≠ l) :
    (∃ j, (refEvidence P).verify ((refEvidence P).tamper ((refEvidence P).run sc) r i l') r = .broken j ∧ (j = i ∨ j = i + 1)) ∨
    (i + 1 = acked sc r ∧ ∃ h, (refEvidence P).verify ((refEvidence P).tamper ((refEvidence P).run sc) r i l') r = .intact (acked sc r) h ∧
      h ≠ (refEvidence P).head ((refEvidence P).run sc) r) :=
  (ref_evidence_conforms L).tamperEvident sc r i l l' hl hne

/-- **Resumable**: after a crash that kept the acknowledged part, `head` is the last acknowledged chunk's digest, and the next append continues from it with no gap and no duplicate (it is `appended`, at index `acked`, and the chain verifies with one more chunk). -/
theorem resume_continues (sc1 sc2 : Script) (r : String) (e : Entry) :
    (refEvidence P).head ((refEvidence P).crash (acked sc1) ((refEvidence P).run (sc1 ++ sc2))) r = (refEvidence P).head ((refEvidence P).run sc1) r ∧
    ((refEvidence P).append ((refEvidence P).crash (acked sc1) ((refEvidence P).run (sc1 ++ sc2))) r (acked sc1 r) e).2 = .appended ∧
    (refEvidence P).verify ((refEvidence P).append ((refEvidence P).crash (acked sc1) ((refEvidence P).run (sc1 ++ sc2))) r (acked sc1 r) e).1 r =
      .intact (acked sc1 r + 1) (P.link ((refEvidence P).head ((refEvidence P).run sc1) r) (P.enc e)) := by
  have h := (ref_evidence_conforms L).resumable sc1 sc2 r e
  exact ⟨h.2.1, h.2.2.2.2.1, h.2.2.2.2.2⟩

end EvidenceNamed

/-- **Non-vacuity of every lawful-parameters theorem**: the library's symbolic parameters meet the laws. -/
theorem witness_lawful : Params.sym.Lawful := VbmJournal.sym_lawful

/-- The reference evidence port conforms for those parameters: `EvidenceConforms` is satisfied, not just assumed. -/
theorem witness_evidence_conforms : EvidenceConforms Params.sym (refEvidence Params.sym) := ref_evidence_conforms witness_lawful

/-- The library's toy parameters: readable, deterministic, and enough to evaluate the operations (not a binding digest). -/
def PT : Params := Params.toy

/-- Three entries for one run, and a script that interleaves a second run. -/
def sc3 : Script := [("run-a", .note 1), ("run-b", .note 7), ("run-a", .note 2), ("run-a", .note 3)]

/-- Ordered: run a holds three chunks, run b one; the chain of run a verifies from genesis, and the two runs do not touch. -/
example : (refEvidence PT).count ((refEvidence PT).run sc3) "run-a" = 3 ∧ (refEvidence PT).count ((refEvidence PT).run sc3) "run-b" = 1 := by decide +kernel
example : (refEvidence PT).verify ((refEvidence PT).run sc3) "run-a" = .intact 3 (headFrom PT PT.genesis [.note 1, .note 2, .note 3]) := by decide +kernel
example : (refEvidence PT).verify ((refEvidence PT).run sc3) "nobody" = .intact 0 PT.genesis := by decide +kernel

/-- Append-only: reading the first two chunks before and after an append gives the same lines. -/
example : (refEvidence PT).read ((refEvidence PT).append ((refEvidence PT).run sc3) "run-a" 3 (.note 4)).1 "run-a" 0 2 =
    (refEvidence PT).read ((refEvidence PT).run sc3) "run-a" 0 2 := by decide +kernel

/-- Idempotent: the same chunk at the same index again says `already` and the store is the same. -/
example : ((refEvidence PT).append ((refEvidence PT).append ((refEvidence PT).run sc3) "run-a" 3 (.note 4)).1 "run-a" 3 (.note 4)).2 = .already ∧
    ((refEvidence PT).append ((refEvidence PT).append ((refEvidence PT).run sc3) "run-a" 3 (.note 4)).1 "run-a" 3 (.note 4)).1 "run-a" =
    ((refEvidence PT).append ((refEvidence PT).run sc3) "run-a" 3 (.note 4)).1 "run-a" := by decide +kernel

/-- Refused, never overwritten: another chunk at an old index is a `conflict`, an index past the end is a `gap`; the store is the same. -/
example : ((refEvidence PT).append ((refEvidence PT).run sc3) "run-a" 1 (.note 9)).2 = .conflict := by decide +kernel
example : ((refEvidence PT).append ((refEvidence PT).run sc3) "run-a" 5 (.note 9)).2 = .gap 3 ∧
    ((refEvidence PT).append ((refEvidence PT).run sc3) "run-a" 5 (.note 9)).1 "run-a" = (refEvidence PT).run sc3 "run-a" := by decide +kernel
example : ((refEvidence PT).append ((refEvidence PT).run sc3) "run-a" 1 (.note 2)).2 = .already := by decide +kernel

/-- **Tamper evident, with the first bad index**: chunk 1 of run a replaced by a line that is not a line: `verify` names index 1. -/
example : (refEvidence PT).verify ((refEvidence PT).tamper ((refEvidence PT).run sc3) "run-a" 1 [1, 2, 3]) "run-a" = .broken 1 := by decide +kernel

/-- Chunk 1 replaced by a well formed line of ANOTHER entry (it verifies alone): the next chunk, sealed on the old digest, is the first bad: index 2. -/
example : (refEvidence PT).verify ((refEvidence PT).tamper ((refEvidence PT).run sc3) "run-a" 1
    (lineOf PT (headFrom PT PT.genesis [.note 1]) (.note 9))) "run-a" = .broken 2 := by decide +kernel

/-- The LAST chunk replaced by a well formed line: the chain verifies, with another head (a chain alone cannot see the tail: the head is what a reader compares). -/
example : (refEvidence PT).verify ((refEvidence PT).tamper ((refEvidence PT).run sc3) "run-a" 2
    (lineOf PT (headFrom PT PT.genesis [.note 1, .note 2]) (.note 9))) "run-a" ≠ .intact 3 (headFrom PT PT.genesis [.note 1, .note 2, .note 3]) := by decide +kernel

/-- **Resumable**: run a had three acknowledged chunks and a fourth unacknowledged; after the crash the head is the third chunk's digest and the next append is chunk index 3, no gap and no duplicate. -/
def scLost : Script := [("run-a", .note 4)]

example : (refEvidence PT).head ((refEvidence PT).crash (acked sc3) ((refEvidence PT).run (sc3 ++ scLost))) "run-a" = headFrom PT PT.genesis [.note 1, .note 2, .note 3] := by decide +kernel
example : (refEvidence PT).count ((refEvidence PT).crash (acked sc3) ((refEvidence PT).run (sc3 ++ scLost))) "run-a" = 3 := by decide +kernel
example : (refEvidence PT).verify ((refEvidence PT).append ((refEvidence PT).crash (acked sc3) ((refEvidence PT).run (sc3 ++ scLost))) "run-a" 3 (.note 5)).1 "run-a" =
    .intact 4 (headFrom PT PT.genesis [.note 1, .note 2, .note 3, .note 5]) := by decide +kernel
example : (refEvidence PT).crash (acked sc3) ((refEvidence PT).run (sc3 ++ scLost)) "run-a" = (refEvidence PT).run sc3 "run-a" ∧
    (refEvidence PT).crash (acked sc3) ((refEvidence PT).run (sc3 ++ scLost)) "run-b" = (refEvidence PT).run sc3 "run-b" := by decide +kernel

/-! ## 9. Witnesses of the telemetry laws

Events are the module `TelemetryEvent`'s own samples (`env0` is its illustrative envelope: the data are strings of no one). `ev n k` is the event at position `n` of run `r0`. -/

/-- The event at position `n` (1-based) of run "r0". -/
def ev (n : Nat) (k : Kind) : Event := ⟨{ TelemetryEvent.env0 with seq := n }, k⟩

/-- The envelope the loss event of a witness is written at: run "r0", position 9. -/
def lenv : Envelope := { TelemetryEvent.env0 with seq := 9 }

def e1 : Event := ev 1 .enqueued
def e2 : Event := ev 2 (.claimed 30)
def e3 : Event := ev 3 (.prepared 4)
def e4 : Event := ev 4 .leaseBeat
def e2' : Event := ev 2 .leaseLapsed

/-- Delivered twice equals delivered once (arrival order scrambled, a redelivery inside the batch). -/
example : deliverL (deliverL [] [e3, e1, e2, e1]).1 [e3, e1, e2, e1] = ((deliverL [] [e3, e1, e2, e1]).1, []) := by decide +kernel
example : (deliverL [] [e3, e1, e2, e1]).1 = [e3, e1, e2] := by decide +kernel
example : (deliverL (deliverL [] [e3, e1, e2, e1]).1 [e3, e1, e2, e1]).1 = (deliverL [] [e3, e1, e2, e1]).1 := deliver_idempotent _ _

/-- Order per run: batches `[e3, e1]` then `[e2]` arrive out of order and are delivered in `seq` order 1, 2, 3. -/
example : (refTelemetry.delivered (refTelemetry.runB [[e3, e1], [e2]]) "r0").map (·.env.seq) = [1, 2, 3] := by
  simp [TelemetryImpl.runB, refTelemetry, deliverL, step, runEvents, SortCore.sortBy, List.mergeSort, List.merge, FlightRecord.seqLe, SortCore.keyLe, e1, e2, e3, ev, dedupeKey, TelemetryEvent.env0]

/-- Another run's events are not in the run: "r1" holds nothing. -/
example : refTelemetry.delivered (refTelemetry.runB [[e3, e1], [e2]]) "r1" = [] := by
  simp [TelemetryImpl.runB, refTelemetry, deliverL, step, runEvents, SortCore.sortBy, e1, e2, e3, ev, dedupeKey, TelemetryEvent.env0]

/-- **A conflict is refused and reported**: `e2'` has the key of `e2` and another kind; the sink keeps `e2`, and the conflict names both. -/
example : conflicts e2 e2' := by decide
example : deliverL [e1, e2] [e2'] = ([e1, e2], [⟨e2, e2'⟩]) := by decide +kernel

/-- The conflict theorem's hypotheses can be met: the keys of `[e1, e2]` are distinct, `e2` is held, and it conflicts with `e2'`. -/
example : deliverL [e1, e2] [e2'] = ([e1, e2], [⟨e2, e2'⟩]) :=
  deliver_conflict [e1, e2] e2 e2' (by simp [NodupKeys, keysOf, dedupeKey, e1, e2, ev, TelemetryEvent.env0]) (by decide) (by decide)

/-- **Counted loss**: a sink with room for 2 is offered 5 data events of one run: it delivers 2 and ONE loss event of count 3; delivered plus the loss counts is 5. -/
def five : List Event := [ev 1 .enqueued, ev 2 .leaseBeat, ev 3 .leaseBeat, ev 4 .leaseBeat, ev 5 .leaseBeat]

example : ((refTelemetry.deliverUnder 2 lenv "leaseBeat" [] five).1 : List Event) = [ev 1 .enqueued, ev 2 .leaseBeat, lossEvent lenv "leaseBeat" 3] := by
  rw [deliverUnder_state]
  have h : ¬ five.length ≤ 2 := by decide
  simp only [h, ↓reduceIte]
  rfl
example : measure (refTelemetry.deliverUnder 2 lenv "leaseBeat" [] five).1 = 5 := by decide +kernel
/-- Nothing dropped, no loss event. -/
example : ((refTelemetry.deliverUnder 5 lenv "leaseBeat" [] five).1 : List Event) = five := by
  rw [deliverUnder_state]
  have h : five.length ≤ 5 := by decide
  simp only [h, ↓reduceIte]
  rfl
example : ((refTelemetry.deliverUnder 9 lenv "leaseBeat" [] five).1 : List Event) = five := by
  rw [deliverUnder_state]
  have h : five.length ≤ 9 := by decide
  simp only [h, ↓reduceIte]
  rfl

/-- Non-vacuity of `loss_counts_drops`: its hypotheses hold for `five` (one run, no loss events, fresh keys, the loss event's key `(r0, 9)` unused). -/
example : (∀ e ∈ five, e.env.run = lenv.run ∧ isLoss e = false) := by decide
example : Fresh [] five lenv := by
  refine ⟨by decide, by simp⟩
example : measure (refTelemetry.delivered (refTelemetry.deliverUnder 2 lenv "leaseBeat" [] five).1 lenv.run) = five.length :=
  loss_counts_drops 2 lenv "leaseBeat" five (by decide) (by refine ⟨by decide, by simp⟩)

/-- **Backpressure**: a buffer of capacity 2 offered 4 events: the first two are `offered`, the third and fourth are `dropped` with the running count 1 then 2, and every offer returned at once. The drain then carries a loss event of count 2. -/
example : (offer 2 Buffer.empty e1).2 = .offered := by decide +kernel
example : (offer 2 (offer 2 Buffer.empty e1).1 e2).2 = .offered := by decide +kernel
example : (offer 2 (offer 2 (offer 2 Buffer.empty e1).1 e2).1 e3).2 = .dropped 1 := by decide +kernel
example : (offer 2 (offer 2 (offer 2 (offer 2 Buffer.empty e1).1 e2).1 e3).1 e4).2 = .dropped 2 := by decide +kernel
example : (drain lenv "x" (offerAll 2 Buffer.empty [e1, e2, e3, e4])).1 = [e1, e2, lossEvent lenv "x" 2] := by decide +kernel
example : measure (drain lenv "x" (offerAll 2 Buffer.empty [e1, e2, e3, e4])).1 = 4 :=
  offer_drain_measure 2 lenv "x" [e1, e2, e3, e4] (by decide)
/-- A capacity of zero drops everything and still never blocks: every offer is `dropped`, the loss event says how many. -/
example : (drain lenv "x" (offerAll 0 Buffer.empty [e1, e2])).1 = [lossEvent lenv "x" 2] := by decide +kernel


/-! ## 10. Object-store evidence boundary helpers

Pure URL construction, auth/conditional headers, HTTP error predicates, and append/verify
decision functions used by `Lung.EvidenceStore` so the I/O adapter decides nothing. -/

/-- Strip at most one trailing `'/'` from a URL endpoint or key prefix. -/
def trimSlash (s : String) : String :=
  match s.toList.reverse with
  | '/' :: rest => String.ofList rest.reverse
  | _ => s

/-- Object URL for chunk `index` of `run` under `endpoint` and `keyPrefix`. -/
def chunkUrl (endpoint keyPrefix run : String) (index : Nat) : String :=
  let base := trimSlash endpoint
  let pfx := trimSlash keyPrefix
  if pfx.isEmpty then s!"{base}/{run}/chunks/{index}"
  else s!"{base}/{pfx}/{run}/chunks/{index}"

/-- Render newline-delimited HTTP headers with optional `Authorization: Bearer` prefix. -/
def bearerHeaders (bearer : Option String) (extra : List String := []) : String :=
  let auth := match bearer with
    | some tok => [s!"Authorization: Bearer {tok}"]
    | none => []
  String.intercalate "\n" (auth ++ extra)

/-- True when an HTTP transport error represents a missing object (404). -/
def isNotFoundErr (e : String) : Bool :=
  e.startsWith "lung:http404:"

/-- True when an HTTP transport error represents a conditional-PUT race (409 or 412). -/
def isRaceErr (e : String) : Bool :=
  e.startsWith "lung:http409:" || e.startsWith "lung:http412:"

/-- Render headers for conditional `PUT` (`If-None-Match: *`) with optional bearer token. -/
def putIfNoneMatchHeaders (bearer : Option String) : String :=
  bearerHeaders bearer ["If-None-Match: *"]

/-- The `appended` outcome of a successful `PUT`. -/
def appendAppended : AppendResult := .appended

/-- Map a `GET` chunk transport error to `ok none` on 404 or `error e` otherwise. -/
def decideGetErr (e : String) : Except String (Option Bytes) :=
  if isNotFoundErr e then .ok none else .error e

/-- Map a `PUT` transport error to `ok ()` when it is a conditional-PUT race (409/412) or `error e` otherwise. -/
def decidePutErr (e : String) : Except String Unit :=
  if isRaceErr e then .ok () else .error e

/-- Pure append decision over stored `chunks` for `(idx, entry)`:
returns `.inl res` when decided without writing (`already`, `conflict`, or `gap chunks.length`),
or `.inr chunk` with the exact hash-chained line to `PUT` when `idx = chunks.length`. -/
def decideAppend (P : Params) (chunks : List Bytes) (idx : Nat) (entry : Entry) : Sum AppendResult Bytes :=
  if idx < chunks.length then
    let expected := lineOf P (headOfLines P P.genesis (chunks.take idx)) entry
    .inl (if chunks[idx]? == some expected then .already else .conflict)
  else if idx > chunks.length then
    .inl (.gap chunks.length)
  else
    .inr (lineOf P (headOfLines P P.genesis chunks) entry)

/-- Pure race-resolution decision when a conditional `PUT` returns 409/412 and `GET` reads `stored`. -/
def resolveRace (stored chunk : Bytes) : AppendResult :=
  if stored == chunk then .already else .conflict

/-- Pure chain-verification decision over stored `chunks`. -/
def verifyChunks (P : Params) (chunks : List Bytes) : VerifyResult :=
  match firstBad P P.genesis 0 chunks with
  | some j => .broken j
  | none => .intact chunks.length (headOfLines P P.genesis chunks)

theorem trimSlash_empty : trimSlash "" = "" := rfl

theorem trimSlash_append_slash (p : String) : trimSlash (p ++ "/") = p := by
  have h : "/".toList = ['/'] := rfl
  simp only [trimSlash, String.toList_append, h, List.reverse_append, List.reverse_cons,
    List.reverse_nil, List.nil_append, List.singleton_append, List.reverse_reverse,
    String.ofList_toList]

theorem chunkUrl_no_prefix (endpoint keyPrefix run : String) (index : Nat)
    (h : (trimSlash keyPrefix).isEmpty = true) :
    chunkUrl endpoint keyPrefix run index = s!"{trimSlash endpoint}/{run}/chunks/{index}" := by
  simp [chunkUrl, h]

theorem chunkUrl_with_prefix (endpoint keyPrefix run : String) (index : Nat)
    (h : (trimSlash keyPrefix).isEmpty = false) :
    chunkUrl endpoint keyPrefix run index = s!"{trimSlash endpoint}/{trimSlash keyPrefix}/{run}/chunks/{index}" := by
  simp [chunkUrl, h]

theorem bearerHeaders_none (extra : List String) :
    bearerHeaders none extra = String.intercalate "\n" extra := rfl

theorem bearerHeaders_some (tok : String) (extra : List String) :
    bearerHeaders (some tok) extra = String.intercalate "\n" (s!"Authorization: Bearer {tok}" :: extra) := rfl

theorem decideGetErr_notFound {e : String} (h : isNotFoundErr e = true) :
    decideGetErr e = .ok none := by
  simp [decideGetErr, h]

theorem decideGetErr_other {e : String} (h : isNotFoundErr e = false) :
    decideGetErr e = .error e := by
  simp [decideGetErr, h]

theorem putIfNoneMatchHeaders_eq (bearer : Option String) :
    putIfNoneMatchHeaders bearer = bearerHeaders bearer ["If-None-Match: *"] := rfl

theorem appendAppended_eq : appendAppended = .appended := rfl

theorem decidePutErr_race {e : String} (h : isRaceErr e = true) :
    decidePutErr e = .ok () := by
  simp [decidePutErr, h]

theorem decidePutErr_other {e : String} (h : isRaceErr e = false) :
    decidePutErr e = .error e := by
  simp [decidePutErr, h]

theorem isRaceErr_409_or_412 (e : String) :
    isRaceErr e = true ↔ (e.startsWith "lung:http409:" = true ∨ e.startsWith "lung:http412:" = true) := by
  simp [isRaceErr]

theorem decideAppend_at_end (P : Params) (chunks : List Bytes) (entry : Entry) :
    decideAppend P chunks chunks.length entry = .inr (lineOf P (headOfLines P P.genesis chunks) entry) := by
  simp [decideAppend]

theorem decideAppend_ne_refEvidence (P : Params) (chunks : List Bytes) (idx : Nat) (entry : Entry)
    (hne : idx ≠ chunks.length) :
    decideAppend P chunks idx entry = .inl ((refEvidence P).append (fun _ => chunks) "" idx entry).2 := by
  unfold decideAppend refEvidence
  by_cases hlt : idx < chunks.length
  · have hne' : ¬ idx = chunks.length := by omega
    simp [hlt, hne']
  · have hgt : idx > chunks.length := by omega
    simp [hlt, hgt, hne]

theorem resolveRace_already_iff (stored chunk : Bytes) :
    resolveRace stored chunk = .already ↔ stored = chunk := by
  unfold resolveRace
  split <;> simp_all

theorem resolveRace_conflict_iff (stored chunk : Bytes) :
    resolveRace stored chunk = .conflict ↔ stored ≠ chunk := by
  unfold resolveRace
  split <;> simp_all

theorem verifyChunks_eq_refEvidence (P : Params) (chunks : List Bytes) (r : String) :
    verifyChunks P chunks = (refEvidence P).verify (fun _ => chunks) r := rfl

-- Non-vacuity witnesses for the object-store boundary helpers
example : trimSlash "http://127.0.0.1:9000/" = "http://127.0.0.1:9000" := by decide
example : trimSlash "runs" = "runs" := by decide
example : chunkUrl "http://127.0.0.1:9000/" "ev/" "run-a" 2 = "http://127.0.0.1:9000/ev/run-a/chunks/2" := by decide
example : chunkUrl "http://127.0.0.1:9000" "" "run-a" 0 = "http://127.0.0.1:9000/run-a/chunks/0" := by decide
example : bearerHeaders (some "tok") ["If-None-Match: *"] = "Authorization: Bearer tok\nIf-None-Match: *" := by decide
example : bearerHeaders none [] = "" := by decide
example : isNotFoundErr "lung:http404:-1:not found" = true := by decide +kernel
example : isNotFoundErr "lung:http500:-1:boom" = false := by decide +kernel
example : isRaceErr "lung:http409:-1:conflict" = true := by decide +kernel
example : isRaceErr "lung:http412:-1:precondition" = true := by decide +kernel
example : isRaceErr "lung:http500:-1:boom" = false := by decide +kernel
example : decideGetErr "lung:http404:-1:not found" = .ok none := by simp [decideGetErr, isNotFoundErr]
example : decideGetErr "lung:http500:-1:boom" = .error "lung:http500:-1:boom" := by simp [decideGetErr, isNotFoundErr]
example : putIfNoneMatchHeaders (some "tok") = "Authorization: Bearer tok\nIf-None-Match: *" := by decide
example : appendAppended = .appended := rfl
example : decidePutErr "lung:http409:-1:conflict" = .ok () := by simp [decidePutErr, isRaceErr]
example : decidePutErr "lung:http412:-1:precondition" = .ok () := by simp [decidePutErr, isRaceErr]
example : decidePutErr "lung:http500:-1:boom" = .error "lung:http500:-1:boom" := by simp [decidePutErr, isRaceErr]
example : resolveRace [1, 2] [1, 2] = .already := by decide
example : resolveRace [1, 2] [1, 3] = .conflict := by decide
example : decideAppend PT [] 0 (.note 1) = .inr (lineOf PT PT.genesis (.note 1)) := by decide +kernel
example : decideAppend PT [lineOf PT PT.genesis (.note 1)] 0 (.note 1) = .inl .already := by decide +kernel
example : decideAppend PT [lineOf PT PT.genesis (.note 1)] 0 (.note 2) = .inl .conflict := by decide +kernel
example : decideAppend PT [lineOf PT PT.genesis (.note 1)] 2 (.note 2) = .inl (.gap 1) := by decide +kernel
example : verifyChunks PT [lineOf PT PT.genesis (.note 1)] = .intact 1 (headFrom PT PT.genesis [.note 1]) := by decide +kernel
example : verifyChunks PT [[1, 2, 3]] = .broken 0 := by decide +kernel

/-! ## 11. Monadic object-store evidence orchestration

Pure monadic combinators over abstract `getChunk`, `putChunk`, and `getEnv` ports so
`Lung.EvidenceStore` contains only transport/env I/O binding and zero orchestration logic. -/

/-- Read chunk `index` of `run` over an abstract `getObj` effect, mapping 404 via `decideGetErr`. -/
def getChunkM {m : Type → Type} [Monad m]
    (getObj : String → m (Except String String))
    (textToBytes : String → Bytes)
    (endpoint keyPrefix run : String) (index : Nat) :
    m (Except String (Option Bytes)) := do
  match ← getObj (chunkUrl endpoint keyPrefix run index) with
  | .error e => pure (decideGetErr e)
  | .ok body => pure (.ok (some (textToBytes body)))

/-- Read all contiguous chunks starting at `idx` until 404 (`none`) or transport error. -/
partial def readAllFromM {m : Type → Type} [Monad m]
    (getChunk : String → Nat → m (Except String (Option Bytes)))
    (run : String) (idx : Nat) (acc : List Bytes) :
    m (Except String (List Bytes)) := do
  match ← getChunk run idx with
  | .error e => pure (.error e)
  | .ok none => pure (.ok acc)
  | .ok (some bs) => readAllFromM getChunk run (idx + 1) (acc ++ [bs])

/-- Read up to `rem` contiguous chunks starting at `idx`, stopping early on 404 (`none`). -/
def readRangeLoopM {m : Type → Type} [Monad m]
    (getChunk : String → Nat → m (Except String (Option Bytes)))
    (run : String) (idx rem : Nat) (acc : List Bytes) :
    m (Except String (List Bytes)) := do
  match rem with
  | 0 => pure (.ok acc)
  | n + 1 =>
    match ← getChunk run idx with
    | .error e => pure (.error e)
    | .ok none => pure (.ok acc)
    | .ok (some bs) => readRangeLoopM getChunk run (idx + 1) n (acc ++ [bs])

/-- Pure monadic `append` orchestration over `readAll`, `putChunk`, and `getChunk` (for 409/412 race resolution). -/
def appendM {m : Type → Type} [Monad m]
    (readAll : String → m (Except String (List Bytes)))
    (putChunk : String → Nat → Bytes → m (Except String Unit))
    (getChunk : String → Nat → m (Except String (Option Bytes)))
    (P : Params) (run : String) (idx : Nat) (entry : Entry) :
    m (Except String AppendResult) := do
  match ← readAll run with
  | .error e => pure (.error e)
  | .ok chunks =>
    match decideAppend P chunks idx entry with
    | .inl res => pure (.ok res)
    | .inr chunk =>
      match ← putChunk run idx chunk with
      | .ok () => pure (.ok appendAppended)
      | .error msg =>
        match decidePutErr msg with
        | .error err => pure (.error err)
        | .ok () =>
          match ← getChunk run idx with
          | .error re => pure (.error re)
          | .ok (some stored) => pure (.ok (resolveRace stored chunk))
          | .ok none => pure (.error msg)

/-- Pure monadic `count` orchestration over `readAll`. -/
def countM {m : Type → Type} [Monad m]
    (readAll : String → m (Except String (List Bytes)))
    (run : String) : m (Except String Nat) := do
  match ← readAll run with
  | .error e => pure (.error e)
  | .ok chunks => pure (.ok chunks.length)

/-- Pure monadic `head` orchestration over `readAll`. -/
def headM {m : Type → Type} [Monad m]
    (readAll : String → m (Except String (List Bytes)))
    (P : Params) (run : String) : m (Except String Digest) := do
  match ← readAll run with
  | .error e => pure (.error e)
  | .ok chunks => pure (.ok (headOfLines P P.genesis chunks))

/-- Pure monadic `verify` orchestration over `readAll`. -/
def verifyM {m : Type → Type} [Monad m]
    (readAll : String → m (Except String (List Bytes)))
    (P : Params) (run : String) : m (Except String VerifyResult) := do
  match ← readAll run with
  | .error e => pure (.error e)
  | .ok chunks => pure (.ok (verifyChunks P chunks))

/-- Pure monadic `openWith` bearer-env resolution and handle construction (failing closed on unset/empty env var without exposing any secret). -/
def openWithM {m : Type → Type} [Monad m] {H : Type}
    (getEnv : String → m (Option String))
    (mk : Option String → H)
    (bearerEnv : Option String) : m (Except String H) := do
  match bearerEnv with
  | none => pure (.ok (mk none))
  | some varName =>
    match ← getEnv varName with
    | some tok =>
      if tok.isEmpty then
        pure (.error s!"evidence store: bearer env var `{varName}` is empty")
      else
        pure (.ok (mk (some tok)))
    | none =>
      pure (.error s!"evidence store: bearer env var `{varName}` is unset")

/-! ### Theorems and non-vacuity witnesses for the monadic orchestration -/

theorem getChunkM_notFound {m : Type → Type} [Monad m] [LawfulMonad m]
    (textToBytes : String → Bytes) (endpoint keyPrefix run : String) (index : Nat)
    (err : String) (h : isNotFoundErr err = true) :
    getChunkM (m := m) (fun _ => pure (.error err)) textToBytes endpoint keyPrefix run index = pure (.ok none) := by
  simp [getChunkM, decideGetErr, h]

theorem getChunkM_ok {m : Type → Type} [Monad m] [LawfulMonad m]
    (textToBytes : String → Bytes) (endpoint keyPrefix run body : String) (index : Nat) :
    getChunkM (m := m) (fun _ => pure (.ok body)) textToBytes endpoint keyPrefix run index =
      pure (.ok (some (textToBytes body))) := by
  simp [getChunkM]

theorem readRangeLoopM_zero {m : Type → Type} [Monad m]
    (getChunk : String → Nat → m (Except String (Option Bytes)))
    (run : String) (idx : Nat) (acc : List Bytes) :
    readRangeLoopM getChunk run idx 0 acc = pure (.ok acc) := rfl

theorem readRangeLoopM_none {m : Type → Type} [Monad m] [LawfulMonad m]
    (run : String) (idx n : Nat) (acc : List Bytes) :
    readRangeLoopM (m := m) (fun _ _ => pure (.ok none)) run idx (n + 1) acc = pure (.ok acc) := by
  simp [readRangeLoopM]

theorem appendM_gap {m : Type → Type} [Monad m] [LawfulMonad m]
    (putChunk : String → Nat → Bytes → m (Except String Unit))
    (getChunk : String → Nat → m (Except String (Option Bytes)))
    (P : Params) (chunks : List Bytes) (run : String) (idx : Nat) (entry : Entry)
    (hgt : idx > chunks.length) :
    appendM (m := m) (fun _ => pure (.ok chunks)) putChunk getChunk P run idx entry =
      pure (.ok (.gap chunks.length)) := by
  have hnotlt : ¬ idx < chunks.length := by omega
  simp [appendM, decideAppend, hnotlt, hgt]

theorem appendM_race_already {m : Type → Type} [Monad m] [LawfulMonad m]
    (P : Params) (chunks : List Bytes) (run : String) (entry : Entry)
    (err : String) (hRace : isRaceErr err = true) :
    let chunk := lineOf P (headOfLines P P.genesis chunks) entry
    appendM (m := m) (fun _ => pure (.ok chunks))
      (fun _ _ _ => pure (.error err))
      (fun _ _ => pure (.ok (some chunk)))
      P run chunks.length entry = pure (.ok .already) := by
  simp [appendM, decideAppend, decidePutErr, hRace, resolveRace]

theorem appendM_race_conflict {m : Type → Type} [Monad m] [LawfulMonad m]
    (P : Params) (chunks : List Bytes) (run : String) (entry : Entry)
    (err : String) (stored : Bytes) (hRace : isRaceErr err = true)
    (hne : stored ≠ lineOf P (headOfLines P P.genesis chunks) entry) :
    appendM (m := m) (fun _ => pure (.ok chunks))
      (fun _ _ _ => pure (.error err))
      (fun _ _ => pure (.ok (some stored)))
      P run chunks.length entry = pure (.ok .conflict) := by
  simp [appendM, decideAppend, decidePutErr, hRace, resolveRace, hne]

theorem countM_ok {m : Type → Type} [Monad m] [LawfulMonad m]
    (chunks : List Bytes) (run : String) :
    countM (m := m) (fun _ => pure (.ok chunks)) run = pure (.ok chunks.length) := by
  simp [countM]

theorem headM_ok {m : Type → Type} [Monad m] [LawfulMonad m]
    (P : Params) (chunks : List Bytes) (run : String) :
    headM (m := m) (fun _ => pure (.ok chunks)) P run = pure (.ok (headOfLines P P.genesis chunks)) := by
  simp [headM]

theorem verifyM_ok {m : Type → Type} [Monad m] [LawfulMonad m]
    (P : Params) (chunks : List Bytes) (run : String) :
    verifyM (m := m) (fun _ => pure (.ok chunks)) P run = pure (.ok (verifyChunks P chunks)) := by
  simp [verifyM]

theorem openWithM_none {m : Type → Type} [Monad m] {H : Type}
    (getEnv : String → m (Option String)) (mk : Option String → H) :
    openWithM getEnv mk none = pure (.ok (mk none)) := rfl

theorem openWithM_unset {m : Type → Type} [Monad m] [LawfulMonad m] {H : Type}
    (mk : Option String → H) (varName : String) :
    openWithM (m := m) (fun _ => pure none) mk (some varName) =
      pure (.error s!"evidence store: bearer env var `{varName}` is unset") := by
  simp [openWithM]

theorem openWithM_empty {m : Type → Type} [Monad m] [LawfulMonad m] {H : Type}
    (mk : Option String → H) (varName : String) :
    openWithM (m := m) (fun _ => pure (some "")) mk (some varName) =
      pure (.error s!"evidence store: bearer env var `{varName}` is empty") := by
  simp [openWithM]

theorem openWithM_some {m : Type → Type} [Monad m] [LawfulMonad m] {H : Type}
    (mk : Option String → H) (varName tok : String) (hne : tok.isEmpty = false) :
    openWithM (m := m) (fun _ => pure (some tok)) mk (some varName) =
      pure (.ok (mk (some tok))) := by
  have hne' : tok ≠ "" := by
    intro h; subst h; simp at hne
  simp [openWithM, hne']

-- Non-vacuity witnesses for the monadic orchestration combinators (using `Id`)
example : getChunkM (m := Id) (fun _ => .error "lung:http404:-1:not found") (fun s => s.toUTF8.toList) "http://127.0.0.1:9000" "runs" "r0" 0 = .ok none := by
  exact getChunkM_notFound _ _ _ _ _ _ (by decide +kernel)

example : readRangeLoopM (m := Id) (fun _ _ => .ok none) "r0" 0 3 [] = .ok [] := rfl

example : appendM (m := Id) (fun _ => .ok []) (fun _ _ _ => .ok ()) (fun _ _ => .ok none) PT "r0" 0 (.note 1) = .ok .appended := by
  show Except.ok appendAppended = Except.ok AppendResult.appended
  rfl

example : appendM (m := Id) (fun _ => .ok []) (fun _ _ _ => .error "lung:http412:-1:precondition")
    (fun _ _ => .ok (some (lineOf PT PT.genesis (.note 1)))) PT "r0" 0 (.note 1) = .ok .already := by
  exact appendM_race_already PT [] "r0" (.note 1) "lung:http412:-1:precondition" (by decide +kernel)

example : countM (m := Id) (fun _ => .ok [[1], [2]]) "r0" = .ok 2 := rfl

example : verifyM (m := Id) (fun _ => .ok [lineOf PT PT.genesis (.note 1)]) PT "r0" =
    .ok (.intact 1 (headFrom PT PT.genesis [.note 1])) := by
  have h1 := verifyM_ok (m := Id) PT [lineOf PT PT.genesis (.note 1)] "r0"
  change verifyM (m := Id) (fun _ => .ok [lineOf PT PT.genesis (.note 1)]) PT "r0" =
    .ok (verifyChunks PT [lineOf PT PT.genesis (.note 1)]) at h1
  rw [h1]
  exact congrArg Except.ok (by decide +kernel : verifyChunks PT [lineOf PT PT.genesis (.note 1)] = .intact 1 (headFrom PT PT.genesis [.note 1]))

example : openWithM (m := Id) (fun _ => none) id (some "TOK") = .error "evidence store: bearer env var `TOK` is unset" := rfl

example : openWithM (m := Id) (fun _ => some "secret-tok") id (some "TOK") = .ok (some "secret-tok") := rfl

end LungSpec.SinkLaws
