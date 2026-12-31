import LeanJson.Compat
import LungSpec.MemoryWiring
import LungSpec.Outcome
import LungSpec.Policy
import LungSpec.JsonRead
/-! # MemoryRetain: automatic retain of the run's typed outcome, behind `LUNG_MEMORY=1` (slice 8 of the Prospecta-as-memory plan, decision 0073)

`MemoryPlan` says WHAT is retained and in what order the journal's facts come (`retain_intent_before_post`, `replay_resends_only_pending`); `MemoryRun.retain` is one retain call. This module binds them to the run: which notes a finished run makes, how
the journal says what was intended and what came of it, what a recovery resends, and the program the interpreter performs. The interpreter (`Lung.CoreMain`) only moves bytes: it reads the journal, stores a text, appends a record, asks the provider.

* **What is retained** (`notesOf`): after the run's one typed outcome (`done`, `doneWithAssumptions`, `blocked`; never a clarification: `notesOf_clarification`), THREE notes into the one write bank the profile names, which is an attached bank
  (`notesOf_scoped`): the brief, the outcome (its tag, and the kind of a blocked one) and the report, each text naming the run (slice 8b: the provider refuses a text it already holds under another key, so a text that read the same on every run could be retained once per bank), under the idempotent keys `lung:<run id>:brief`, `lung:<run id>:outcome`, `lung:<run id>:report` (`key`). The notes are built from the typed fields only: the brief as it was
  given, the outcome's tag and kind, the report as the run reported it; never a tool's output, a reasoning or an assumption's or a citation's text (`outcomeText_congr`). A brief or a report that is empty makes no note. No write bank, a switch off: no note (`notesOf_off`, `notesOf_no_bank`).
* **The journal says it first** (`intentRec`, `settledRec`): for each note the text is STORED (a `put` record), then the write-ahead record `memory.retain {key, scope, text}` (the handle of the stored text) is appended, for ALL the notes, and only then the first POST;
  a confirmed retain or terminal refusal settles the key. `memory.pending` reports an uncertain attempt without settling it. Recovery resends only outstanding intentions (`pendingNotes_pending`), once each, to the original authorized write bank. The REST receiver must honor `expected_state`.
* **When** (`planOf`): a finished run's record `outcome` is in its journal, no intent is yet (a run retains once: `planOf_after_intent`), and the profile names a write bank (`retainDue`). A journal that already holds intents only resends the pending ones, and a recovery of a finished
  run (no brief or report in hand) never makes a note (`planOf_resend_only`).
* **What a failure is** (`send`, `sayRetain`): an uncertain transport attempt is pending; a permission, scope, conflict or retention refusal is terminal. Both leave a typed reason in the journal AND one line on
  standard error, never an exception and never a refusal of the run: the run has ended before the first note is stored and its report, exit code and outcome are unchanged (`retainEnd_off`: with nothing due no effect runs).
* **Off is today** (`retainDue_off`): with the switch off, or no write bank, nothing is read, stored, journaled or sent.

NOT proved: that the interpreter performs this in this order (`scripts/test_core_recover.sh`, cases J-P, run the real binary against the mock provider), that the provider keeps what it acknowledges, that its retention attestation is true (the trust ledger, `module:Lung.Memory`).
RESIDUAL, named: a process death in the instant between the first and the last intent record leaves the notes with no intent unmade (a lesson lost, never a duplicate and never a failure); a run whose process died before its outcome is recovered, ends in the recovery, and retains there.
Pure: no I/O, no heuristic. -/
open LeanJson.Compat

namespace LungSpec.MemoryRetain
open LungSpec LungSpec.MemoryWire LungSpec.MemoryPlan LungSpec.MemoryWiring LungSpec.MemoryRun
open LungSpec.Records (mkObj_get)

/-! ## The notes of a finished run -/

/-- The variable that names the run (data: the pool's item, a caller's own id). Unset or empty is a fresh id the interpreter mints. -/
def runIdVar : String := "LUNG_RUN_ID"

/-- The run's id: the variable's value when it is a non-empty text, else the fresh id. -/
def runIdOf (set : Option String) (fresh : String) : String :=
  match set with
  | some s => if s = "" then fresh else s
  | none => fresh

/-- The two lowercase hex digits of a byte. -/
def hexByte (b : Nat) : String := String.ofList [Nat.digitChar (b / 16 % 16), Nat.digitChar (b % 16)]

/-- **A fresh run id** from random bytes the interpreter draws: their hex, two digits each. Only a name for the source: no decision reads it. -/
def freshId (bs : List Nat) : String := String.join (bs.map hexByte)

theorem hexByte_length (b : Nat) : (hexByte b).length = 2 := by simp [hexByte]

example : freshId [0, 171, 255] = "00abff" := by decide +kernel

/-- The three parts of a run that are retained. -/
inductive Part where
  | brief | outcome | report
  deriving DecidableEq, Repr

def Part.word : Part → String
  | .brief => "brief"
  | .outcome => "outcome"
  | .report => "report"

/-- **The retain key** (decision 0073): `lung:<run id>:<brief|outcome|report>`. A resend or a replay names the same source. -/
def key (runId : String) (p : Part) : String := s!"lung:{runId}:{p.word}"

/-- The three keys of a run are three: one source each (a witness, for one id). -/
example : key "r1" .brief ≠ key "r1" .outcome ∧ key "r1" .brief ≠ key "r1" .report ∧ key "r1" .outcome ≠ key "r1" .report := by decide +kernel

/-- The outcome as one word for a note: its tag, and the kind of a blocked one in parentheses (`done`, `blocked(redBase)`). Typed fields only. -/
def outcomeWord (o : VbmWork.Outcome) : String :=
  o.tag.name ++ (match kindOf o with | some k => "(" ++ k.name ++ ")" | none => "")

/-- The first line of a text (all of it when it has one line; no bound on its length). -/
def firstLine (t : String) : String := String.ofList (t.toList.takeWhile (· != '\n'))

/-- **The notes' texts carry the run id** (slice 8b): the provider refuses (409) a text it already holds under another key, and a run's outcome and report used to read the same on every run (`outcome: done`, `[done]`), so only the first run of a bank could retain them. The brief's note
is the brief under the run's name; the outcome's is its word and the brief's first line; the report's is the report under the run's name and the outcome's word. A run's notes are unique to the run by construction, and the same run (a resend after a crash, `notesOf` over the same journal) writes the same bytes. -/
def briefText (runId brief : String) : String := "brief of run " ++ runId ++ ": " ++ brief

def outcomeText (runId brief : String) (o : VbmWork.Outcome) : String :=
  "outcome " ++ outcomeWord o ++ " of run " ++ runId ++ ": " ++ firstLine brief

def reportText (runId report : String) (o : VbmWork.Outcome) : String :=
  "report of run " ++ runId ++ " (" ++ outcomeWord o ++ "): " ++ report

/-- **Only the tag and the kind enter the outcome's text**: two outcomes with the same tag and kind give the same text, whatever their assumptions, reasons or citations say. -/
theorem outcomeText_congr (runId brief : String) (o o' : VbmWork.Outcome) (ht : o.tag = o'.tag) (hk : kindOf o = kindOf o') : outcomeText runId brief o = outcomeText runId brief o' := by
  simp [outcomeText, outcomeWord, ht, hk]

/-- Witnesses (the second-run case of the live report): the same brief and the same outcome in two runs give three different texts in each, and every text names its run; a blocked outcome names its kind. -/
example : briefText "r1" "fix it" ≠ briefText "r2" "fix it" ∧ outcomeText "r1" "fix it" (.done []) ≠ outcomeText "r2" "fix it" (.done []) ∧ reportText "r1" "fixed" (.done []) ≠ reportText "r2" "fixed" (.done []) := by decide +kernel
example : outcomeText "r1" "fix it\nmore lines" (.done []) = "outcome done of run r1: fix it" := by decide +kernel
example : reportText "r1" "all green" (.done []) = "report of run r1 (done): all green" := by decide +kernel
example : reportText "r1" "why" (.blocked .redBase "why" []) = "report of run r1 (blocked(redBase)): why" := by decide +kernel

/-- **The one text a note is posted with**: redacted through the same door (`Policy.redactText`) as the journal's store, so the intent, the stored text and the post are one text (`intent_post_same_text`). -/
def postText (n : Note) : String := Policy.redactText n.text

/-- **The intent, the stored text and the post are one text**: `postText n` is `Policy.redactText n.text`, which is what `Store.put` writes into the journal. -/
theorem intent_post_same_text (n : Note) : postText n = Policy.redactText n.text := rfl

/-- **The notes of a finished run**: the brief, the outcome and the report, into the write bank, under the three keys, each text naming the run (`briefText`, `outcomeText`, `reportText`) and redacted through `Policy.redactText`; none for a clarification, with the switch off, with no write bank, for a brief or a report that is empty or a request the provider may not act on. -/
def notesOf (c : Config) (runId : String) (brief report : String) (o : VbmWork.Outcome) : List Note :=
  match c.writeBank with
  | none => []
  | some b =>
    if c.on && o.tag != .needsClarification then
      [(Part.brief, brief, briefText runId brief), (.outcome, "the outcome note is always made", outcomeText runId brief o), (.report, report, reportText runId report o)].filterMap fun (p, src, t) =>
        let n : Note := ⟨b, Policy.redactText t, key runId p⟩
        if src != "" && n.request.permitted c.banks && n.request.ok then some n else none
    else []

theorem notesOf_off (c : Config) (runId brief report : String) (o : VbmWork.Outcome) (h : c.on = false) : notesOf c runId brief report o = [] := by
  unfold notesOf; split <;> simp [h]

theorem notesOf_no_bank (c : Config) (runId brief report : String) (o : VbmWork.Outcome) (h : c.writeBank = none) : notesOf c runId brief report o = [] := by
  simp [notesOf, h]

/-- **A clarification is a question, not a lesson**: never retained. -/
theorem notesOf_clarification (c : Config) (runId brief report q d : String) (cs : List VbmWork.Citation) :
    notesOf c runId brief report (.needsClarification q d cs) = [] := by
  unfold notesOf; split <;> simp [VbmWork.Outcome.tag]

/-- **Every note goes to the write bank, which is attached**, under one of the run's three keys, with the switch on. -/
theorem notesOf_scoped (c : Config) (runId brief report : String) (o : VbmWork.Outcome) (n : Note) (h : n ∈ notesOf c runId brief report o) :
    c.on = true ∧ c.writeBank = some n.bank ∧ n.bank ∈ c.banks ∧ n.request.permitted c.banks = true ∧ n.request.ok = true ∧ ∃ p, n.key = key runId p := by
  unfold notesOf at h
  split at h
  · simp at h
  · rename_i b hb
    by_cases hc : (c.on && o.tag != .needsClarification) = true
    · simp only [hc, ite_true] at h
      obtain ⟨⟨p, t⟩, hm, hn⟩ := List.mem_filterMap.1 h
      simp only at hn
      split at hn
      · rename_i hg
        cases hn
        simp only [Bool.and_eq_true] at hg hc
        obtain ⟨⟨_, h2⟩, h3⟩ := hg
        refine ⟨hc.1, hb, ?_, h2, h3, p, rfl⟩
        simpa [Note.request, LungSpec.MemoryWire.permitted_retain] using h2
      · simp at hn
    · simp [hc] at h

/-- Witnesses: a done run makes three notes into the write bank, with the three keys; a blocked one adds its kind; a clarification, none. -/
private def cfg : Config := ⟨true, false, ["cls", "dom"], some "dom"⟩
example : (notesOf cfg "r1" "fix the bug" "fixed" (.done [])).map (·.key) = ["lung:r1:brief", "lung:r1:outcome", "lung:r1:report"] := by
  native_decide
example : (notesOf cfg "r1" "fix" "fixed" (.done [])).map (·.bank) = ["dom", "dom", "dom"] := by
  native_decide
example : (notesOf cfg "r1" "fix" "r" (.blocked .redBase "why" [⟨"c1", "raw tool output"⟩])).map (·.text) = ["brief of run r1: fix", "outcome blocked(redBase) of run r1: fix", "report of run r1 (blocked(redBase)): r"] := by
  native_decide
example : notesOf cfg "r1" "fix" "r" (.needsClarification "q" "d" []) = [] := by decide +kernel
-- an empty brief makes no brief note; a foreign write bank makes none
example : (notesOf cfg "r1" "" "r" (.done [])).map (·.key) = ["lung:r1:outcome", "lung:r1:report"] := by
  native_decide
example : notesOf { cfg with writeBank := some "identity" } "r1" "fix" "r" (.done []) = [] := by
  simp [notesOf, cfg, Note.request, Request.permitted, Request.ok, key, Part.word, VbmWork.Outcome.tag]
example : notesOf { cfg with on := false } "r1" "fix" "r" (.done []) = [] ∧ notesOf { cfg with writeBank := none } "r1" "fix" "r" (.done []) = [] := by decide +kernel
-- a credential-shaped word in the brief or report is redacted in the note, and the intent, stored text and post are one text
example :
    (notesOf cfg "r1" "fix [REDACTED]" "kept [REDACTED]" (.done [])).map (·.text) =
      ["brief of run r1: fix [REDACTED]", "outcome done of run r1: fix [REDACTED]", "report of run r1 (done): kept [REDACTED]"]
    ∧ (notesOf cfg "r1" "fix [REDACTED]" "kept [REDACTED]" (.done [])).all (fun n => postText n == n.text && Policy.redactText n.text == n.text) = true := by
  native_decide

/-! ## The journal's records -/

/-- Atomic strict ZDR handoff §2: “Never downgrade on retry.” Record the
strict floor before any strict write intent or strict retry. It applies to
this journal, including tool notes. Legacy journals without the marker
can only use the current profile; no prior policy is inferred. -/
def strictFloor : Entry := .record "memory.require_zdr" "true"

def strictSeen (es : List Entry) : Bool := es.any fun
  | .record kind _ => kind == "memory.require_zdr"
  | _ => false

def retryConfig (c : Config) (es : List Entry) : Config :=
  {c with zdr := c.zdr || strictSeen es}

theorem retry_strict (c : Config) (before after : List Entry) :
    (retryConfig c (before ++ strictFloor :: after)).zdr = true := by
  simp [retryConfig, strictSeen, strictFloor]

theorem retry_policy (c : Config) (es : List Entry) :
    (retryConfig c es).zdr = true ↔ c.zdr = true ∨ strictSeen es = true := by
  simp [retryConfig]

example : (retryConfig {cfg with zdr := false} [strictFloor]).zdr = true := by decide +kernel

def intentKind : String := "memory.retain"
/-- The write-ahead record of a note the AGENT chose to keep with the `memory_retain` tool (slice 9, `LungSpec.MemoryTools`): the same fields as `memory.retain`, a kind of its own, so the run's one automatic retain (`planOf`) is not mistaken for it. -/
def noteIntentKind : String := "memory.note"
def retainedKind : String := "memory.retained"
def unretainedKind : String := "memory.unretained"

/-- The write-ahead record's JSON: the key, the scope (the bank) and the handle of the stored text. -/
def intentJson (n : Note) (h : Nat) : Json := Json.mkObj [("key", n.key), ("scope", n.bank), ("text", h)]

/-- The write-ahead record: `memory.retain {key, scope, text}`. -/
def intentRec (n : Note) (h : Nat) : Entry := .record intentKind (intentJson n h).compress

/-- The write-ahead record of a tool's note: `memory.note {key, scope, text}` (slice 9). -/
def noteIntentRec (n : Note) (h : Nat) : Entry := .record noteIntentKind (intentJson n h).compress

/-- The terminal record of a retain: what the provider answered (the id it stored the note under), or the typed reason it was not retained. -/
def settledRec (key : String) : RetainOutcome → Entry
  | .retained id => .record retainedKind (Json.mkObj [("key", key), ("id", id)]).compress
  | .unavailable r => .record unretainedKind (Json.mkObj (("key", Json.str key) :: r.fields.map (fun p => (p.1, p.2)))).compress

/-- An intent as the journal holds it. -/
structure Intent where
  key : String
  scope : String
  text : Nat
  deriving DecidableEq, Repr

/-- A whole-number field of a record; anything else is `none`. -/
private def getS (j : Json) (k : String) : Option String := (j.getObjVal? k).toOption.bind (·.getStr?.toOption)
private theorem getS_of {j : Json} {k s : String} (h : j.getObjVal? k = .ok (Json.str s)) : getS j k = some s := by
  simp [getS, h, Json.getStr?, Except.toOption, pure, Except.pure]

def getN (j : Json) (k : String) : Option Nat := (j.getObjVal? k).toOption.bind (·.getNat?.toOption)

def Intent.ofJson (j : Json) : Option Intent := do
  pure ⟨← getS j "key", ← getS j "scope", ← getN j "text"⟩

def intentOf : Entry → Option Intent
  | .record k j => if k = intentKind ∨ k = noteIntentKind then (Json.parse j).toOption.bind Intent.ofJson else none
  | _ => none

/-- An intent of the run's AUTOMATIC retain (`memory.retain`), as opposed to a note the agent kept with the tool (`memory.note`). -/
def autoIntent : Entry → Bool
  | .record k j => k == intentKind && (intentOf (.record k j)).isSome
  | _ => false

/-- The key a terminal record settles. -/
def settledKey : Entry → Option String
  | .record k j => if k = retainedKind ∨ k = unretainedKind then (Json.parse j).toOption.bind (getS · "key") else none
  | _ => none

/-- **The write-ahead record reads back as written** (its JSON; the text round trip of `compress` and `parse` is the toolchain's, as everywhere in the journal's records). -/
theorem intent_roundtrip (n : Note) (h : Nat) : Intent.ofJson (intentJson n h) = some ⟨n.key, n.bank, h⟩ := by
  have g : ∀ {k : String} {v : Json}, (k, v) ∈ ([("key", Json.str n.key), ("scope", Json.str n.bank), ("text", Json.num (JsonNumber.fromNat h))] : List (String × Json)) →
      (intentJson n h).getObjVal? k = .ok v := fun hm => mkObj_get _ ["key", "scope", "text"] rfl (by decide) hm
  have e1 := getS_of (g (k := "key") (v := Json.str n.key) (by simp))
  have e2 := getS_of (g (k := "scope") (v := Json.str n.bank) (by simp))
  have e3 := g (k := "text") (v := Json.num (JsonNumber.fromNat h)) (by simp)
  have e4 : getN (intentJson n h) "text" = some h := by simp [getN, e3]; rfl
  simp [Intent.ofJson, e1, e2, e4]

/-- **The write-ahead record is found again** by the reader that a recovery uses (given the toolchain's round trip of `compress` and `parse` on that JSON). -/
theorem intentOf_intentRec (n : Note) (h : Nat) (hp : Json.parse (intentJson n h).compress = .ok (intentJson n h)) : intentOf (intentRec n h) = some ⟨n.key, n.bank, h⟩ := by
  simp [intentOf, intentRec, intentKind, hp, Except.toOption, intent_roundtrip n h]

/-- The stored text under a handle. -/
def textAt (es : List Entry) (h : Nat) : Option String :=
  es.findSome? fun
    | .put h' t => if h' = h then some t else none
    | _ => none

/-- **The notes a recovery resends**: the intents of the journal with no terminal record, each with the text it stored. -/
def pendingNotes (es : List Entry) : List Note :=
  (es.filterMap intentOf).filterMap fun i =>
    if es.any (fun e => settledKey e == some i.key) then none else (textAt es i.text).map fun t => ⟨i.scope, t, i.key⟩

/-- **Only an intent with no terminal record is resent**, with the text it stored (`MemoryPlan.replay_resends_only_pending`, over the journal's own records). -/
theorem pendingNotes_pending (es : List Entry) (n : Note) (h : n ∈ pendingNotes es) :
    ∃ i ∈ es.filterMap intentOf, i.key = n.key ∧ i.scope = n.bank ∧ es.any (fun e => settledKey e == some n.key) = false ∧ textAt es i.text = some n.text := by
  unfold pendingNotes at h
  obtain ⟨i, hi, hn⟩ := List.mem_filterMap.1 h
  by_cases hs : es.any (fun e => settledKey e == some i.key) = true
  · simp [hs] at hn
  · have hs' : es.any (fun e => settledKey e == some i.key) = false := by simpa using hs
    simp only [hs', Bool.false_eq_true, ↓reduceIte] at hn
    obtain ⟨t, ht, hnt⟩ := Option.map_eq_some_iff.1 hn
    subst hnt
    exact ⟨i, hi, rfl, rfl, hs', ht⟩

/-- **A settled key is never pending**: a terminal record for a key keeps its intent out of the resend. -/
theorem pendingNotes_settled (es : List Entry) (n : Note) (h : es.any (fun e => settledKey e == some n.key) = true) : n ∉ pendingNotes es := by
  intro hm
  obtain ⟨i, _, hk, _, hf, _⟩ := pendingNotes_pending es n hm
  simp [h] at hf

/-! ## What a finished run owes -/

/-- A retain is due only for a wiring that names a write bank (the switch is on, being a wiring at all). -/
def retainDue (w : Option Wiring) : Option Wiring := w.filter fun x => x.config.writeBank.isSome

theorem retainDue_off : retainDue none = none := rfl

/-- **Whether the interpreter does anything at the end of a run**: a retain is due (the switch is on and the profile names a write bank). The interpreter's guard is this value passed to a helper, never its own branch. -/
def owesRetain (w : Option Wiring) : Bool := (retainDue w).isSome

theorem owesRetain_off : owesRetain none = false := rfl

theorem retainDue_no_bank (x : Wiring) (h : x.config.writeBank = none) : retainDue (some x) = none := by simp [retainDue, h]

/-- What the run owes the provider: the notes still to be intended (`fresh`) and the ones intended already and not settled (`resend`). -/
structure Plan where
  fresh : List Note
  resend : List Note

/-- **The plan** from the journal as it is now. `resend`: every intent with no terminal record, whoever made it (the run's own, or a note the agent kept with the tool: slice 9). `fresh`: a journal that holds an AUTOMATIC intent makes no more (a run retains once);
else, with the run's brief and report in hand (`ctx`) and its one `outcome` record, the notes of that outcome; else nothing. A recovery of a finished run has no brief or report in hand (`ctx = none`), so it can only resend. -/
def planOf (c : Config) (runId : String) (ctx : Option (String × String)) (es : List Entry) : Plan :=
  ⟨if es.any autoIntent then []
   else
    match ctx, LungSpec.Outcome.outcomeOf es with
    | some (b, r), some o => notesOf c runId b r o
    | _, _ => [], pendingNotes es⟩

/-- **A run retains once**: with an automatic intent in the journal nothing fresh is made, and what is resent is what is pending. -/
theorem planOf_after_intent (c : Config) (runId : String) (ctx : Option (String × String)) (es : List Entry) (h : es.any autoIntent = true) :
    (planOf c runId ctx es).fresh = [] ∧ (planOf c runId ctx es).resend = pendingNotes es := by
  simp [planOf, h]

/-- **A recovery of a finished run only resends**. -/
theorem planOf_resend_only (c : Config) (runId : String) (es : List Entry) : (planOf c runId none es).fresh = [] := by
  unfold planOf; split <;> simp_all

/-- **No outcome, no note**: a journal with no `outcome` record (a crash, a session round) owes nothing fresh. -/
theorem planOf_no_outcome (c : Config) (runId : String) (ctx : Option (String × String)) (es : List Entry) (h : LungSpec.Outcome.outcomeOf es = none) :
    (planOf c runId ctx es).fresh = [] := by
  unfold planOf; split <;> simp [h]

/-- **A finished run makes its notes**: no automatic intent yet, its one outcome record in the journal and the brief and report in hand: the fresh notes are the notes of that outcome, and what is resent is what is pending. -/
theorem planOf_fresh (c : Config) (runId b r : String) (es : List Entry) (o : VbmWork.Outcome) (hi : es.any autoIntent = false) (ho : LungSpec.Outcome.outcomeOf es = some o) :
    (planOf c runId (some (b, r)) es).fresh = notesOf c runId b r o ∧ (planOf c runId (some (b, r)) es).resend = pendingNotes es := by
  simp [planOf, hi, ho]

/-- **Whether a recovery of a finished run has anything to resend**: a retain is due and an intent of the journal has no terminal record. Only then is the journal opened as its writer. -/
def resendOwed (w : Option Wiring) (es : List Entry) : Bool := (retainDue w).any fun x => !(planOf x.config "" none es).resend.isEmpty

theorem resendOwed_off (es : List Entry) : resendOwed none es = false := rfl

theorem resendOwed_nothing (x : Wiring) (es : List Entry) (h : pendingNotes es = []) : resendOwed (some x) es = false := by
  have : (planOf x.config "" none es).resend = [] := by simp [planOf, h]
  by_cases hs : x.config.writeBank.isSome = true <;> simp [resendOwed, retainDue, hs, this]

/-! ## The program the interpreter performs -/

/-- The words of one settled retain, said on standard error: the key and the outcome, never the note's text. A retain that did not happen is loud. -/
def sayRetain (key : String) : RetainOutcome → String
  | .retained _ => s!"[memory] retained {key}"
  | .unavailable r => s!"[memory] NOT retained {key}: {r.say} (journaled as memory.unretained; the run is unaffected)"

/-- Decision 0073, slice 8: “a recovery resends” the intents with no terminal
record. A transport failure is not a receipt. Inspect the substrate tag before
`reasonOfError` merges HTTP refusals and outages. Never classify by body text. -/
def delivery (c : Config) (reply : Except String String) : Except Reason RetainOutcome :=
  match reply with
  | .error e => match e.splitOn ":" with
    | "lung" :: tag :: _ :: _ => match tag with
      | "http401" | "http403" => .ok (.unavailable .scope)
      | "http409" => .ok (.unavailable .conflict)
      | "transport" | "timeout" | "output" | "http408" | "http429"
      | "http500" | "http502" | "http503" | "http504" => .error (reasonOfError e)
      | _ => .ok (retainOutcome c reply)
    | _ => .ok (retainOutcome c reply)
  | .ok _ => .ok (retainOutcome c reply)

def pendingRec (key : String) (r : Reason) : Entry :=
  .record "memory.pending" (Json.mkObj [("key", .str key), ("reason", .str r.word)]).compress

theorem pending_does_not_settle (key : String) (r : Reason) :
    settledKey (pendingRec key r) = none := by simp [settledKey, pendingRec, retainedKind, unretainedKind]

theorem refusal_terminal (c : Config) (e ra : String) (rest : List String)
    (h : e.splitOn ":" = "lung" :: "http403" :: ra :: rest) :
    delivery c (.error e) = .ok (.unavailable .scope) := by
  simp [delivery, h]

#guard "lung:http403:-1:timeout".splitOn ":" == ["lung", "http403", "-1", "timeout"]

theorem outage_pending (c : Config) (e ra : String) (rest : List String)
    (h : e.splitOn ":" = "lung" :: "transport" :: ra :: rest) :
    delivery c (.error e) = .error (reasonOfError e) := by simp [delivery, h]

#guard "lung:transport:-1:down".splitOn ":" == ["lung", "transport", "-1", "down"]

/-- Do not retry into a read-only attachment if the profile changed. -/
def deliver {m : Type → Type} [Monad m] (post : PostM m) (c : Config) (n : Note) : m (Except Reason RetainOutcome) := do
  unless c.writeBank == some n.bank do return .ok (.unavailable .scope)
  let some q := retainPlan c {n with text := postText n} | return .ok (.unavailable .scope)
  return delivery c (← post (q.forTransport c.zdr).compress)

/-- One attempt per note. Only another explicit recovery can retry it. -/
def send {m : Type → Type} [Monad m] (post : String → m (Except String String)) (append : Entry → m Unit) (say' : String → m Unit) (c : Config) : List Note → m Unit
  | [] => pure ()
  | n :: ns => do
    match ← deliver post c n with
    | .error r =>
      append (pendingRec n.key r)
      say' s!"[memory] delivery pending {n.key}: {r.word} (journaled as memory.pending; the run is unaffected)"
    | .ok o =>
      append (settledRec n.key o)
      say' (sayRetain n.key o)
    send post append say' c ns

/-- **Write ahead**: each note's text stored (the store journals it first), then its intent appended, then the hook; the notes whose text was stored are the notes intended. -/
def intend {m : Type → Type} [Monad m] (store : String → m Payload) (append : Entry → m Unit) (afterIntent : m Unit) : List Note → m (List Note)
  | [] => pure []
  | n :: ns => do
    match ← store n.text with
    | .ref h _ =>
      append (intentRec n h)
      afterIntent
      let rest ← intend store append afterIntent ns
      pure (n :: rest)
    | .failure _ => intend store append afterIntent ns

/-- **The retain of a finished run, as a program over its effects** (the shape of `MemoryWiring.recallBlock`): when the plan owes nothing NONE of them runs; else EVERY intent is journaled, then the provider is connected to and each note
(the resent ones first) is posted and settled. The interpreter supplies the effects and nothing else; which notes, which key, what a failure is and what is said are the spec's. -/
def retainEnd {m : Type → Type} [Monad m] (connect : Settings → m (String → m (Except String String))) (store : String → m Payload) (append : Entry → m Unit) (afterIntent : m Unit) (say' : String → m Unit)
    (w : Option Wiring) (runId : String) (ctx : Option (String × String)) (es : List Entry) : m Unit :=
  match retainDue w with
  | none => pure ()
  | some x =>
    let p := planOf x.config runId ctx es
    if p.fresh.isEmpty && p.resend.isEmpty then pure ()
    else do
      let c := retryConfig x.config es
      if x.config.zdr && !strictSeen es then append strictFloor
      let intended ← intend store append afterIntent p.fresh
      send (← connect x.settings) append say' c (p.resend ++ intended)

/-- **Nothing due, nothing performed**: with no write bank (or the switch off) the program is `pure ()`, whatever the effects. -/
theorem retainEnd_off {m : Type → Type} [Monad m] (connect : Settings → m (String → m (Except String String))) (store : String → m Payload) (append : Entry → m Unit) (afterIntent : m Unit) (say' : String → m Unit)
    (w : Option Wiring) (runId : String) (ctx : Option (String × String)) (es : List Entry) (h : retainDue w = none) :
    retainEnd connect store append afterIntent say' w runId ctx es = pure () := by
  simp [retainEnd, h]

/-- **Nothing owed, nothing performed**: a plan with no note makes no effect. -/
theorem retainEnd_nothing_owed {m : Type → Type} [Monad m] (connect : Settings → m (String → m (Except String String))) (store : String → m Payload) (append : Entry → m Unit) (afterIntent : m Unit) (say' : String → m Unit)
    (w : Option Wiring) (x : Wiring) (runId : String) (ctx : Option (String × String)) (es : List Entry) (hw : retainDue w = some x)
    (h1 : (planOf x.config runId ctx es).fresh = []) (h2 : (planOf x.config runId ctx es).resend = []) :
    retainEnd connect store append afterIntent say' w runId ctx es = pure () := by
  simp [retainEnd, hw, h1, h2]



private theorem lookup_insertEntry_ne' {α : Type} {k k' : String} {v : α} (hne : k ≠ k') :
    ∀ l : List (String × α), SMap.lookup k (SMap.insertEntry k' v l) = SMap.lookup k l
  | [] => by simp +decide [SMap.insertEntry, SMap.lookup, hne]
  | (k'', v'') :: t => by
    unfold SMap.insertEntry
    split
    · simp [SMap.lookup, hne]
    · split
      · rename_i heq; subst heq; simp [SMap.lookup, hne]
      · by_cases h1 : k = k''
        · subst h1; simp [SMap.lookup]
        · simp [SMap.lookup, h1, lookup_insertEntry_ne' hne t]

private theorem mkObj_get_miss (l : List (String × Json)) (k : String)
    (hm : ∀ p ∈ l, p.1 ≠ k) :
    (Json.mkObj l).getObjVal? k = .error s!"property not found: {k}" := by
  have hnone : (SMap.ofList l).get? k = none := by
    change (l.foldl (fun acc p => acc.insert p.1 p.2) SMap.empty).get? k = none
    have go : ∀ (m : SMap Json) (rest : List (String × Json)),
        m.get? k = none → (∀ p ∈ rest, p.1 ≠ k) →
        (rest.foldl (fun acc p => acc.insert p.1 p.2) m).get? k = none := by
      intro m rest hm0 hne
      induction rest generalizing m with
      | nil => exact hm0
      | cons p t ih =>
        rw [List.foldl_cons]
        apply ih
        · change SMap.lookup k (SMap.insertEntry p.1 p.2 m.entries) = none
          rw [lookup_insertEntry_ne' (Ne.symm (hne p (List.mem_cons_self ..)))]
          exact hm0
        · intro q hq; exact hne q (List.mem_cons_of_mem _ hq)
    exact go SMap.empty l rfl hm
  simp [Json.mkObj, Json.getObjVal?, hnone, throw, throwThe, MonadExceptOf.throw]

/-! ## Zero-Disk Docs write-ahead journaling (`doc.write` / `doc.written` / `doc.unwritten`) -/

/-- Journal record kinds for `doc_write` intent-before-post journaling and `--recover` replay. -/
def docIntentKind : String := "doc.write"
def docWrittenKind : String := "doc.written"
def docUnwrittenKind : String := "doc.unwritten"
def docObservedKind : String := "doc.observed"

/-- A document write intent as the journal holds it (keyed by `key = doc:<runId>:<n>`, content stored in-journal under `text` handle). -/
structure DocIntent where
  key : String
  bank : String
  path : String
  text : Nat
  expectedVersion : Option Nat := none
  author : String := ""
  reason : String := ""
  deriving DecidableEq, Repr

/-- JSON representation of a `DocIntent` record (`doc.write`). -/
def docIntentJson (key bank path : String) (h : Nat)
    (expectedVersion : Option Nat := none) (author : String := "") (reason : String := "") : Json :=
  Json.mkObj ([("key", Json.str key), ("bank", Json.str bank), ("path", Json.str path), ("text", (h : Json))] ++
    (match expectedVersion with | some n => [("expected_version", (n : Json))] | none => []) ++
    (if author != "" then [("author", .str author)] else []) ++
    (if reason != "" then [("reason", .str reason)] else []))

/-- Write-ahead record `doc.write`. -/
def docIntentRec (key bank path : String) (h : Nat)
    (expectedVersion : Option Nat := none) (author : String := "") (reason : String := "") : Entry :=
  .record docIntentKind (docIntentJson key bank path h expectedVersion author reason).compress

/-- Terminal record `doc.written` or `doc.unwritten` for a `doc.write` intent. -/
def docSettledRec (key : String) : DocPutOutcome → Entry
  | .written m => .record docWrittenKind
      (Json.mkObj [("key", .str key), ("bank", .str m.bank), ("path", .str m.path), ("version", (m.version : Json))]).compress
  | .unavailable r => .record docUnwrittenKind
      (Json.mkObj (("key", Json.str key) :: r.fields.map (fun p => (p.1, p.2)))).compress

/-- Decode a `DocIntent` from JSON (`none` if any required field is missing or malformed). -/
def DocIntent.ofJson (j : Json) : Option DocIntent := do
  let key ← getS j "key"
  let bank ← getS j "bank"
  let path ← getS j "path"
  let text ← getN j "text"
  let expectedVersion ← optNat j "expected_version"
  let author := (← optStr j "author").getD ""
  let reason := (← optStr j "reason").getD ""
  if key != "" && bank != "" && path != "" then
    pure ⟨key, bank, path, text, expectedVersion, author, reason⟩
  else none

/-- Read a `doc.write` intent entry from the journal. -/
def docIntentOf : Entry → Option DocIntent
  | .record k j => if k = docIntentKind then (Json.parse j).toOption.bind DocIntent.ofJson else none
  | _ => none

/-- Read the key settled by a `doc.written` or `doc.unwritten` terminal record. -/
def docSettledKey : Entry → Option String
  | .record k j => if k = docWrittenKind ∨ k = docUnwrittenKind ∨ k = docObservedKind then (Json.parse j).toOption.bind (getS · "key") else none
  | _ => none

/-- A pending `doc_write` ready for `--recover` replay: the intent together with its stored redacted content. -/
structure PendingDocWrite where
  intent : DocIntent
  content : String
  deriving DecidableEq, Repr

/-- **Pending `doc_write` intents for `--recover`**: every `doc.write` intent with no `doc.written`/`doc.unwritten` terminal record, paired with its stored text. -/
def pendingDocWrites (es : List Entry) : List PendingDocWrite :=
  (es.filterMap docIntentOf).filterMap fun i =>
    if es.any (fun e => docSettledKey e == some i.key) then none
    else (textAt es i.text).map fun c => ⟨i, c⟩

/-- **Only an unsettled `doc.write` intent is pending** for `--recover`, with its stored text. -/
theorem pendingDocWrites_pending (es : List Entry) (p : PendingDocWrite) (h : p ∈ pendingDocWrites es) :
    p.intent ∈ es.filterMap docIntentOf ∧ es.any (fun e => docSettledKey e == some p.intent.key) = false ∧ textAt es p.intent.text = some p.content := by
  unfold pendingDocWrites at h
  obtain ⟨i, hi, hp⟩ := List.mem_filterMap.1 h
  by_cases hs : es.any (fun e => docSettledKey e == some i.key) = true
  · simp [hs] at hp
  · have hs' : es.any (fun e => docSettledKey e == some i.key) = false := by simpa using hs
    simp only [hs', Bool.false_eq_true, ↓reduceIte] at hp
    obtain ⟨c, hc, hpc⟩ := Option.map_eq_some_iff.1 hp
    subst hpc
    exact ⟨hi, hs', hc⟩

/-- **A settled `doc.write` key is never pending** in `--recover`. -/
theorem pendingDocWrites_settled (es : List Entry) (p : PendingDocWrite)
    (h : es.any (fun e => docSettledKey e == some p.intent.key) = true) : p ∉ pendingDocWrites es := by
  intro hm
  have ⟨_, hf, _⟩ := pendingDocWrites_pending es p hm
  simp [h] at hf

/-- **Round trip of `docIntentJson`**: when `key`, `bank`, `path` are non-empty, `DocIntent.ofJson` recovers the exact `DocIntent`. -/
theorem docIntent_roundtrip (key bank path : String) (h : Nat)
    (ev : Option Nat) (au rs : String)
    (hk : key ≠ "") (hb : bank ≠ "") (hp : path ≠ "") :
    DocIntent.ofJson (docIntentJson key bank path h ev au rs) = some ⟨key, bank, path, h, ev, au, rs⟩ := by
  have g : ∀ {k : String} {v : Json}, (k, v) ∈ ([("key", .str key), ("bank", .str bank), ("path", .str path), ("text", (h : Json))] ++
      (match ev with | some n => [("expected_version", (n : Json))] | none => []) ++
      (if au != "" then [("author", .str au)] else []) ++
      (if rs != "" then [("reason", .str rs)] else [])) →
      (docIntentJson key bank path h ev au rs).getObjVal? k = .ok v := fun {k} {v} hm => by
    unfold docIntentJson
    cases ev <;> by_cases ha : au != "" <;> by_cases hr : rs != ""
    all_goals simp only [ha, hr, Bool.false_eq_true, ↓reduceIte, List.append_nil] at hm ⊢
    · exact mkObj_get _ ["key", "bank", "path", "text", "author", "reason"] rfl (by decide +kernel) hm
    · exact mkObj_get _ ["key", "bank", "path", "text", "author"] rfl (by decide +kernel) hm
    · exact mkObj_get _ ["key", "bank", "path", "text", "reason"] rfl (by decide +kernel) hm
    · exact mkObj_get _ ["key", "bank", "path", "text"] rfl (by decide +kernel) hm
    · exact mkObj_get _ ["key", "bank", "path", "text", "expected_version", "author", "reason"] rfl (by decide +kernel) hm
    · exact mkObj_get _ ["key", "bank", "path", "text", "expected_version", "author"] rfl (by decide +kernel) hm
    · exact mkObj_get _ ["key", "bank", "path", "text", "expected_version", "reason"] rfl (by decide +kernel) hm
    · exact mkObj_get _ ["key", "bank", "path", "text", "expected_version"] rfl (by decide +kernel) hm
  have ekey := getS_of (g (k := "key") (v := .str key) (by simp))
  have ebank := getS_of (g (k := "bank") (v := .str bank) (by simp))
  have epath := getS_of (g (k := "path") (v := .str path) (by simp))
  have etext : getN (docIntentJson key bank path h ev au rs) "text" = some h := by
    have := g (k := "text") (v := (h : Json)) (by simp)
    simp [getN, this, LungSpec.getNat_coe, Except.toOption]
  have eev : optNat (docIntentJson key bank path h ev au rs) "expected_version" = some ev := by
    cases ev with
    | none =>
      have hm : (docIntentJson key bank path h none au rs).getObjVal? "expected_version" = .error "property not found: expected_version" := by
        unfold docIntentJson
        apply mkObj_get_miss
        intro pr hpr
        simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hpr
        rcases hpr with ((h1 | h1 | h1 | h1) | h1) | h1
        all_goals try (subst h1; simp)
        all_goals try (by_cases ha : au != "" <;> simp [ha] at h1 <;> subst h1 <;> simp)
        all_goals try (by_cases hr : rs != "" <;> simp [hr] at h1 <;> subst h1 <;> simp)
      simp [optNat, hm]
    | some n =>
      have hm := g (k := "expected_version") (v := (n : Json)) (by simp)
      simp [optNat, hm, LungSpec.getNat_coe]
  have eau : optStr (docIntentJson key bank path h ev au rs) "author" = some (if au != "" then some au else none) := by
    by_cases ha : au != ""
    · have hm := g (k := "author") (v := .str au) (by simp [ha])
      simp [optStr, hm, ha]
    · have hm : (docIntentJson key bank path h ev au rs).getObjVal? "author" = .error "property not found: author" := by
        unfold docIntentJson
        apply mkObj_get_miss
        intro pr hpr
        simp only [ha, Bool.false_eq_true, ↓reduceIte, List.append_nil, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hpr
        rcases hpr with ((h1 | h1 | h1 | h1) | h1) | h1
        all_goals try (subst h1; simp)
        all_goals try (cases ev <;> simp at h1 <;> subst h1 <;> simp)
        all_goals try (split at h1 <;> simp at h1 <;> subst h1 <;> simp)
      simp [optStr, hm, ha]
  have ers : optStr (docIntentJson key bank path h ev au rs) "reason" = some (if rs != "" then some rs else none) := by
    by_cases hr : rs != ""
    · have hm := g (k := "reason") (v := .str rs) (by simp [hr])
      simp [optStr, hm, hr]
    · have hm : (docIntentJson key bank path h ev au rs).getObjVal? "reason" = .error "property not found: reason" := by
        unfold docIntentJson
        apply mkObj_get_miss
        intro pr hpr
        simp only [hr, Bool.false_eq_true, ↓reduceIte, List.append_nil, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hpr
        rcases hpr with ((h1 | h1 | h1 | h1) | h1) | h1
        all_goals try (subst h1; simp)
        all_goals try (cases ev <;> simp at h1 <;> subst h1 <;> simp)
        all_goals try (split at h1 <;> simp at h1 <;> subst h1 <;> simp)
      simp [optStr, hm, hr]
  simp only [DocIntent.ofJson, ekey, ebank, epath, etext, eev, eau, ers, bind, Option.bind, pure]
  by_cases ha : au != "" <;> by_cases hr : rs != ""
  · simp [hk, hb, hp, ha, hr]
  · have hre : rs = "" := by simpa using hr
    subst hre; simp [hk, hb, hp, ha]
  · have hae : au = "" := by simpa using ha
    subst hae; simp [hk, hb, hp, hr]
  · have hae : au = "" := by simpa using ha
    have hre : rs = "" := by simpa using hr
    subst hae; subst hre; simp [hk, hb, hp]

/-- A `doc.write` intent does not count as an automatic `memory.retain` (`autoIntent`). -/
theorem docIntent_not_autoIntent (key bank path : String) (h : Nat) (ev : Option Nat) (au rs : String) :
    autoIntent (docIntentRec key bank path h ev au rs) = false := by
  simp [autoIntent, docIntentRec, docIntentKind, intentKind]

/-- J4: losing a reply is not a refusal. A read can establish recipient
state, not which writer produced it. Never rely on attribution for this. -/
inductive DocEffect where
  | settled (result : DocPutOutcome)
  | observed (version : Nat)
  | pending (reason : Reason)

def successorMatches (bank path content : String) (expected : Nat) (d : DocRecord) : Bool :=
  d.bank == bank && d.path == path && d.version == expected + 1 &&
    d.evidence.truncated == some false && d.content == content

theorem observed_exact (b p text : String) (n : Nat) (d : DocRecord)
    (h : successorMatches b p text n d = true) :
    d.bank = b ∧ d.path = p ∧ d.version = n + 1 ∧ d.evidence.truncated = some false ∧ d.content = text := by
  simp only [successorMatches, Bool.and_eq_true, beq_iff_eq] at h
  exact ⟨h.1.1.1.1,h.1.1.1.2,h.1.1.2,h.1.2,h.2⟩

private def received : DocRecord := ⟨"b","p",2,"new","time","",{truncated := some false}⟩
example : successorMatches "b" "p" "new" 1 received = true := by decide
example : successorMatches "b" "p" "new" 1 {received with evidence := {truncated := some true}} = false := by decide

/-- The read uses the same bank, provider and retention constraints as the write. -/
def observeDoc {m : Type → Type} [Monad m] (post : PostM m) (c : Config)
    (bank path : String) (version : Option Nat) : m DocGetOutcome := do
  let req := DocRequest.docGet bank path version
  unless req.permitted c.banks && req.ok do return .unavailable .scope
  match ← post req.toJson.compress with
  | .error e => return .unavailable (reasonOfError e)
  | .ok raw => match Json.parse raw with
    | .error _ => return .unavailable .malformed
    | .ok j => return settleDocGet c.zdr c.banks ((decodeDocGet j).forRequest req)

/-- Before CAS replay require evidence that its predecessor is still current.
If it advanced, inspect the original successor, not any later similar text. -/
def reconcileDoc {m : Type → Type} [Monad m] (post : PostM m) (c : Config)
    (bank path content : String) (n : Nat) : m (Option DocEffect) := do
  match ← observeDoc post c bank path none with
  | .notFound => return if n == 0 then none else some (.pending .provider)
  | .unavailable r => return some (.pending r)
  | .found d =>
    if d.version == n then return none
    if d.version < n then return some (.pending .provider)
    let observed ← if d.version == n+1 then pure (DocGetOutcome.found d)
      else observeDoc post c bank path (some (n+1))
    let .found v := observed | return some (.pending .provider)
    if successorMatches bank path content n v then return some (.observed v.version)
    if v.evidence.truncated != some false then return some (.pending .malformed)
    return some (.settled (.unavailable .conflict))

/-- **Words said on stderr for a settled `doc_write`** (typed, never includes document body). -/
def sayDocWrite (key : String) : DocPutOutcome → String
  | .written m => s!"[memory] doc written {key} ({m.bank}/{m.path} v{m.version})"
  | .unavailable r => s!"[memory] doc NOT written {key}: {r.say} (journaled as {docUnwrittenKind})"

/-- Share the same receiver check between normal delivery and crash recovery.
A lost reply to a conditional write is never reason to issue a second PUT now. -/
def deliverDoc {m : Type → Type} [Monad m] (post : PostM m) (c : Config)
    (req : DocRequest) (replay : Bool) : m DocEffect := do
  let .docPut b p text expected _ _ := req | return .settled (.unavailable .scope)
  if replay then
    if let some n := expected then
      if let some result ← reconcileDoc post c b p text n then return result
  let response ← post req.toJson.compress
  let outcome := match response with
    | .ok raw => match Json.parse raw with
      | .ok j => settleWrite c.zdr c.banks b p expected j
      | .error _ => .unavailable .malformed
    | .error err => match delivery c (.error err) with
      | .ok (.unavailable r) => .unavailable r
      | _ => .unavailable (reasonOfError err)
  if let some n := expected then
    if let .unavailable reason := outcome then
      if [.transport,.timeout,.provider,.malformed].contains reason.kind then
        return (← reconcileDoc post c b p text n).getD (.pending reason)
  return .settled outcome

def recordDoc {m : Type → Type} [Monad m] (append : Entry → m Unit) (say' : String → m Unit)
    (key : String) (effect : DocEffect) : m Unit := do
  match effect with
  | .settled o => append (docSettledRec key o); say' (sayDocWrite key o)
  | .observed v =>
    append (.record docObservedKind (Json.mkObj [("key",.str key),("version",toJson v)]).compress)
    say' s!"[memory] observed intended revision {v} for {key}; writer unconfirmed"
  | .pending r =>
    append (.record "doc.pending" (Json.mkObj [("key",.str key),("reason",.str r.word)]).compress)
    say' s!"[memory] document effect unknown for {key}: {r.word}"

/-- **Whether `--recover` has any unsettled `doc.write` intents** when memory is on. -/
def docResendOwed (w : Option Wiring) (es : List Entry) : Bool :=
  w.isSome && !(pendingDocWrites es).isEmpty

theorem docResendOwed_off (es : List Entry) : docResendOwed none es = false := rfl

/-- **Replay one pending `doc_write`** for `--recover`: only if its bank is attached (`DocRequest.permitted`), post `doc_put` and append `doc.written` / `doc.unwritten`. -/
def sendDocWrites {m : Type → Type} [Monad m] (post : String → m (Except String String))
    (append : Entry → m Unit) (say' : String → m Unit) (c : Config) (stories : Option StoryGrant) : List PendingDocWrite → m Unit
  | [] => pure ()
  | p :: ps => do
    let author := (stories.map (·.author)).getD p.intent.author
    let req : DocRequest := .docPut p.intent.bank p.intent.path (Policy.redactText p.content) p.intent.expectedVersion author p.intent.reason
    let o ←
      if req.permitted c.banks && req.ok && permitsPut stories p.intent.bank p.intent.path p.intent.expectedVersion then
        deliverDoc post c req true
      else pure (.settled (.unavailable .scope))
    recordDoc append say' p.intent.key o
    sendDocWrites post append say' c stories ps

/-- Non-vacuity witnesses for `doc.write` intent round trip and `pendingDocWrites`. -/
example : DocIntent.ofJson (docIntentJson "doc:r1:0" "b1" "AGENTS.md" 7 (some 2) "agent" "sync") =
    some ⟨"doc:r1:0", "b1", "AGENTS.md", 7, some 2, "agent", "sync"⟩ := by native_decide
example : pendingDocWrites
    [ .put 7 "hello"
    , docIntentRec "doc:r1:0" "b1" "AGENTS.md" 7 (some 2) "agent" "sync"
    , .put 8 "done"
    , docIntentRec "doc:r1:1" "b1" "TODO.md" 8
    , docSettledRec "doc:r1:1" (.written ⟨"b1", "TODO.md", 1, "2026-12-01", "agent"⟩) ]
    = [⟨⟨"doc:r1:0", "b1", "AGENTS.md", 7, some 2, "agent", "sync"⟩, "hello"⟩] := by native_decide

end LungSpec.MemoryRetain