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
  after each POST ONE terminal record, `memory.retained {key, id}` or `memory.unretained {key, reason}`. A recovery reads those records (`pendingNotes`): the intents with no terminal record, with the text from the stored one. It resends exactly those
  (`pendingNotes_pending`), once each, and a repeat is harmless (the key: `MemoryWire.retain_idempotent`, by source).
* **When** (`planOf`): a finished run's record `outcome` is in its journal, no intent is yet (a run retains once: `planOf_after_intent`), and the profile names a write bank (`retainDue`). A journal that already holds intents only resends the pending ones, and a recovery of a finished
  run (no brief or report in hand) never makes a note (`planOf_resend_only`).
* **What a failure is** (`send`, `sayRetain`): a retain that cannot be made (the provider is down, garbage, a refused bearer, a deployment that requires zero data retention and a provider that does not attest it, a bank that is not attached) is `memory.unretained` with its typed reason in the journal AND one line on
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

/-- **Send**: each note posted once (`MemoryRun.retain`: the scope and ZDR rules are the spec's) with `postText n` (`Policy.redactText n.text`), its ONE terminal record appended and said, in order. -/
def send {m : Type → Type} [Monad m] (post : String → m (Except String String)) (append : Entry → m Unit) (say' : String → m Unit) (c : Config) : List Note → m Unit
  | [] => pure ()
  | n :: ns => do
    let o ← MemoryRun.retain post c { n with text := postText n }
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
      let intended ← intend store append afterIntent p.fresh
      send (← connect x.settings) append say' x.config (p.resend ++ intended)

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

end LungSpec.MemoryRetain
