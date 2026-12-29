import LungSpec.MemoryRun
import LungSpec.CoreMainRead
import LungSpec.MemoryBanks
import LungSpec.MemoryBlock
import LungSpec.MemoryPlan
import LungSpec.MemoryWire
import LungSpec.Actor
import LungSpec.Codec
import LungSpec.HostDrive
import LungSpec.Turn
import LungSpec.MemoryRecallJudge
import LungSpec.MemoryPromote
import LeanJson.Compat
/-! # MemoryWiring: automatic recall, behind `LUNG_MEMORY=1` (slice 7 of the Prospecta-as-memory plan)

`MemoryPlan` is WHEN and WHERE, `MemoryRun` is what the handler does with the provider's bytes, `MemoryBlock` is what the agent machine does with a recalled block (`memoryReply`). This module is what binds them in the
run: what the switch and the profile mean, whether a commission or a round recalls, what the interpreter puts in front of the first event, and the words it says. The interpreter (`Lung.CoreMain`) only performs: it reads two
environment variables, asks the provider through `Lung.Memory`, stores the block and puts the event first.

* **The switch** (`switchOf`): `LUNG_MEMORY` is unset, empty or `0` (off, today's run) or `1` (on); any other value is a usage refusal that names the set, never a silent off (the `LUNG_CACHE` shape: `switchOf_closed`).
* **The profile** (`wiringOf`, `ofEnv`): `LUNG_MEMORY_PROFILE` is a JSON object with the keys of `MemoryRun.settingsOf` (`memory_url`, `memory_token_env`, and `memory_timeout_ms`, the one key with a documented default: 30000 ms) and three more, `memory_banks` (the attached scopes' banks: a list
  of non-empty texts), `memory_zdr` (whether the deployment requires zero data retention: a boolean, no default of ours, since a default here would be a policy) and `memory_write_bank` (OPTIONAL, slice 8: the one attached bank the run's outcome is retained into; absent is no retain, and a bank that is not one of `memory_banks` refuses the run: `writeBankOf`). A switch that is on with a profile that is missing, not JSON or wrong in one key
  refuses the run before any effect (`ofEnv_on_missing`, `ofEnv_bad_json`); a token is never in the profile, only the NAME of its variable.
* **When it recalls** (`due`): exactly `MemoryPlan.recallDue` over the profile's banks (`due_iff`): off or no attached bank is never a recall (`due_off`, `due_no_scopes`), a commission or a round is, and the interpreter asks it at no other moment.
* **What it puts first** (`front`, `startQueueOf`, `contQueueOf`): the block, as stored text, becomes ONE `memoryReply` event (key, handle, size) with no inbox id, ahead of the commission's or the round's own delivery.
  **Off is today** (`startQueueOf_none`, `contQueueOf_none`): with nothing recalled the queue is exactly `CoreMainRead.startQueue first` (and the session's, unchanged), so the events, the journal and the request bytes are today's;
  the interpreter stores nothing, journals nothing and calls nothing in that case. `wired_first_step`: the memory event's step does NOTHING but record it (the machine's `memory_cannot_prompt`, at the host's step), so the journal holds
  the recalled block BEFORE the first model call, which is issued by the delivery that follows it; a replay reads that record (`MemoryBlock.memory_replay_step`) and the recovery has no code that asks the provider (`MemoryPlan.replay_never_calls`).
* **The context** (`MemoryPlan.roundActs`, reconciled in this slice): the block is first, the brief follows. A consequence worth naming: the context's first block is the one the elision keeps and a handoff's rebase keeps as "the
  commission", so with the switch on that block is the recalled one and the brief is an ordinary block (elidable when bulky: its whole stays in the store under its handle).
* **What it says** (`say`): one line on standard error naming the outcome (never a record's text). A recall that was not consulted also leaves ONE journal record with its typed reason (`unavailableRec`, `failureRec`); a bank the provider does not know is `scope` with the provider's `detail`, in the line and in the record (`say`, `unavailableRec`).

What is NOT proved: that the interpreter performs this (the cases run the real binary against `scripts/mock_llm.py`'s provider, in `test_core_recover.sh`; the handler's suite is `Lung.MemoryCheck`); that
the provider tells the truth about a bank or its retention (the trust ledger, `module:Lung.Memory`); that a model obeys a quotation as data. Pure: no I/O, no heuristic. A leaf like `MemoryRun`: it imports the umbrella, so the umbrella does not import it. -/
open LeanJson.Compat

namespace LungSpec.MemoryWiring
open LungSpec LungSpec.System
open LungSpec.MemoryPlan (Config Moment recallDue)
open LungSpec.MemoryRun (Settings settingsOf missingText badText)

/-! ## The switch and the profile -/

def var : String := "LUNG_MEMORY"
def profileVar : String := "LUNG_MEMORY_PROFILE"
def banksKey : String := "memory_banks"
def zdrKey : String := "memory_zdr"
def writeBankKey : String := "memory_write_bank"
def toolsKey : String := "memory_tools"
def staticDocsKey : String := "static_docs"
def dynamicDocsKey : String := "dynamic_docs"

/-- The switch as a value of a closed set: unset, empty or `0` is off, `1` is on, anything else is no setting (`none`: refused). -/
def switchOf : Option String → Option Bool
  | none => some false
  | some "" => some false
  | some "0" => some false
  | some "1" => some true
  | some _ => none

theorem switchOf_closed (v : Option String) : (switchOf v).isSome = true ↔ v = none ∨ v = some "" ∨ v = some "0" ∨ v = some "1" := by
  rcases v with _ | s
  · simp [switchOf]
  · by_cases h0 : s = ""
    · subst h0; simp [switchOf]
    · by_cases h1 : s = "0"
      · subst h1; simp [switchOf]
      · by_cases h2 : s = "1"
        · subst h2; simp [switchOf]
        · have : switchOf (some s) = none := by
            unfold switchOf; split <;> simp_all
          simp [this, h0, h1, h2]

/-- The usage line of a value outside the set. -/
def usageSay (v : Option String) : String :=
  s!"lung-agent: {var}=(the value here) is not a value this run takes: it is unset, empty or `0` (memory off, the default) or `1` (on). Got: {v.getD "(unset)"}"

/-- The line of a switch that is on and has no profile to say where the provider is. -/
def noProfileText : String :=
  s!"lung: memory: {var}=1 needs {profileVar}, a JSON object with the keys {MemoryRun.urlKey}, {MemoryRun.tokenEnvKey}, {banksKey} and {zdrKey} (no default), and optionally {MemoryRun.timeoutKey} (default {MemoryRun.defaultTimeoutMs} ms) and {writeBankKey} (an attached bank the outcome is retained into; none: no retain)"

def notJsonText : String := s!"lung: memory: {profileVar} is not a JSON object"

/-- The attached banks: a list of non-empty texts. An empty list is valid (nothing attached: no recall). -/
def banksOf (prof : Json) : Except String (List String) :=
  match prof.getObjVal? banksKey with
  | .ok (.arr a) => a.toList.mapM fun
      | .str s => if s = "" then .error (badText banksKey "a list of non-empty texts") else .ok s
      | _ => .error (badText banksKey "a list of non-empty texts")
  | .ok .null => .error (missingText banksKey)
  | .ok _ => .error (badText banksKey "a list of non-empty texts")
  | .error _ => .error (missingText banksKey)

/-- Whether the deployment requires zero data retention: a boolean, stated. -/
def zdrOf (prof : Json) : Except String Bool :=
  match prof.getObjVal? zdrKey with
  | .ok (.bool b) => .ok b
  | .ok .null => .error (missingText zdrKey)
  | .ok _ => .error (badText zdrKey "true or false")
  | .error _ => .error (missingText zdrKey)

/-- The bank the run's outcome is retained into: absent (or `null`) is none (no retain); present, a non-empty text that is one of the attached banks, so a retain can only ever go to an attached bank. -/
def writeBankOf (prof : Json) (banks : List String) : Except String (Option String) :=
  match prof.getObjVal? writeBankKey with
  | .error _ => .ok none
  | .ok .null => .ok none
  | .ok (.str s) => if s ≠ "" ∧ s ∈ banks then .ok (some s) else .error (badText writeBankKey s!"one of {banksKey}")
  | .ok _ => .error (badText writeBankKey s!"one of {banksKey}")

/-- Optional `memory_tools` key (S10): absent (or `null`) is `none` (legacy: tools follow `banks` / `writeBank`); private archive probing requires an explicit `probe_private`, never a legacy default. -/
def toolsOf (prof : Json) : Except String (Option (List String)) :=
  match prof.getObjVal? toolsKey with
  | .error _ => .ok none
  | .ok .null => .ok none
  | .ok (.arr a) =>
    let dec : Json → Except String String
      | .str s => if s ∈ ["search", "retain", "probe_private"] then .ok s else .error (badText toolsKey "search, retain or probe_private")
      | _ => .error (badText toolsKey "search, retain or probe_private")
    (a.toList.mapM dec).map some
  | .ok _ => .error (badText toolsKey "search, retain or probe_private")

/-- Optional doc-path list key (`static_docs` or `dynamic_docs`, I-23): absent (or `null`) is `none` (legacy: no doc hydration); present, a list of non-empty doc paths. -/
def docListOfKey (prof : Json) (key : String) : Except String (Option (List String)) :=
  match prof.getObjVal? key with
  | .error _ => .ok none
  | .ok .null => .ok none
  | .ok (.arr a) =>
    let dec : Json → Except String String
      | .str s => if s = "" then .error (badText key "a list of non-empty texts") else .ok s
      | _ => .error (badText key "a list of non-empty texts")
    (a.toList.mapM dec).map some
  | .ok _ => .error (badText key "a list of non-empty texts")

/-- Optional `static_docs` key (I-23): document paths hydrated once at run start into the KV prefix-cached head. -/
def staticDocsOf (prof : Json) : Except String (Option (List String)) :=
  docListOfKey prof staticDocsKey

/-- Optional `dynamic_docs` key (I-23): document paths hydrated per-turn into the tail. -/
def dynamicDocsOf (prof : Json) : Except String (Option (List String)) :=
  docListOfKey prof dynamicDocsKey

/-- 4.1.4: one audience per bank and signed session. Only the named dynamic
stories may be revised. The launcher isolates each audience's inputs and credentials;
this grant does not authenticate a principal or decide what an observation means. -/
structure StoryGrant where
  bank : String
  author : String
  paths : List String
  probePrincipal : Option String
  deriving DecidableEq

def storyGrantOf (prof : Json) (banks : List String) (wb : Option String)
    (fixed dynamic tools : Option (List String)) : Except String (Option StoryGrant) := do
  let privateProbe := (tools.getD []).contains "probe_private"
  let .ok _ := prof.getObjVal? "story_paths" | do
    if privateProbe then throw "probe_private requires a confined story profile"
    return none
  let err := "story_paths requires a confined chat, one bank, no note writes and dynamic, non-static paths"
  let some paths ← docListOfKey prof "story_paths" | throw err
  let [bank] := banks | throw err
  let .ok a := prof.getObjVal? "round_archive" | throw err
  let author := jstr a "agent_id"
  unless wb.isNone && !author.trimAscii.isEmpty && jstr a "bank" == bank &&
      !(jstr a "principal").trimAscii.isEmpty && !(jstr a "session_id").trimAscii.isEmpty &&
      paths.all (fun p => (dynamic.getD []).contains p && !(fixed.getD []).contains p) do throw err
  let reader := if privateProbe then some (jstr a "principal") else none
  return some ⟨bank,author,paths,reader⟩

/-- Initial writes and interrupted writes use the same revision and grant check. -/
def permitsPut (grant : Option StoryGrant) (bank path : String) (expected : Option Nat) : Bool :=
  match grant with
  | none => true
  | some g => bank == g.bank && g.paths.contains path && expected.isSome

theorem story_write_bound (g : StoryGrant) (b p : String) (v : Option Nat)
    (h : permitsPut (some g) b p v = true) : b = g.bank ∧ p ∈ g.paths ∧ ∃ n, v = some n := by
  simpa [permitsPut, and_assoc, Option.isSome_iff_exists] using h

example : permitsPut (some ⟨"b","a",["trip","repair"],none⟩) "b" "trip" (some 2) = true := by decide
example : permitsPut (some ⟨"b","a",["trip"],none⟩) "b" "trip" none = false := rfl
example : permitsPut (some ⟨"b","a",["trip"],none⟩) "b" "diary" (some 1) = false := by decide

/-- Where and how to reach the provider, and what is attached. -/
structure Wiring where
  settings : Settings
  config : Config
  stories : Option StoryGrant := none

/-- Doc-hydration configuration parsed from the profile (`static_docs`, `dynamic_docs`). -/
structure DocHydrationConfig where
  staticDocs : Option (List String) := none
  dynamicDocs : Option (List String) := none
  deriving DecidableEq, Repr

/-- Extract `DocHydrationConfig` (`static_docs` and `dynamic_docs`) from a profile JSON object. -/
def docHydrationOf (prof : Json) : Except String DocHydrationConfig := do
  let staticDocs ← staticDocsOf prof
  let dynamicDocs ← dynamicDocsOf prof
  pure { staticDocs, dynamicDocs }

/-- The wiring of a profile: the first key that is wrong refuses. The write bank is the profile's, when it names one (slice 8), `memory_tools` is validated (S10), and `static_docs`/`dynamic_docs` are validated (I-23). -/
def wiringOf (prof : Json) : Except String Wiring := do
  let settings ← settingsOf prof
  let banks ← banksOf prof
  let zdr ← zdrOf prof
  let writeBank ← writeBankOf prof banks
  let _tools ← toolsOf prof
  let fixed ← staticDocsOf prof
  let dynamic ← dynamicDocsOf prof
  let stories ← storyGrantOf prof banks writeBank fixed dynamic _tools
  pure { settings, config := { on := true, zdr, banks, writeBank }, stories }

theorem writeBankOf_attached (prof : Json) (banks : List String) (b : String) (h : writeBankOf prof banks = .ok (some b)) : b ∈ banks := by
  unfold writeBankOf at h
  split at h
  · simp at h
  · simp at h
  · split at h
    · rename_i hc; simp at h; subst h; exact hc.2
    · simp at h
  · simp at h

/-- **A write bank is an attached bank**: whatever the profile, a wiring that was made has a write bank only among its banks. -/
theorem wiringOf_write_attached (prof : Json) (w : Wiring) (h : wiringOf prof = .ok w) (b : String) (hb : w.config.writeBank = some b) : b ∈ w.config.banks := by
  unfold wiringOf at h
  cases h1 : settingsOf prof with
  | error e => simp [h1, bind, Except.bind] at h
  | ok s =>
    cases h2 : banksOf prof with
    | error e => simp [h1, h2, bind, Except.bind] at h
    | ok banks =>
      cases h3 : zdrOf prof with
      | error e => simp [h1, h2, h3, bind, Except.bind] at h
      | ok z =>
        cases h4 : writeBankOf prof banks with
        | error e => simp [h1, h2, h3, h4, bind, Except.bind] at h
        | ok wb =>
          cases h5 : toolsOf prof with
          | error e => simp [h1, h2, h3, h4, h5, bind, Except.bind] at h
          | ok ts =>
            cases h6 : staticDocsOf prof with
            | error e => simp [h1, h2, h3, h4, h5, h6, bind, Except.bind] at h
            | ok sds =>
              cases h7 : dynamicDocsOf prof with
              | error e => simp [h1, h2, h3, h4, h5, h6, h7, bind, Except.bind] at h
              | ok dds =>
                cases h8 : storyGrantOf prof banks wb sds dds ts with
                | error => simp [h1,h2,h3,h4,h5,h6,h7,h8,bind,Except.bind] at h
                | ok stories =>
                  simp [h1,h2,h3,h4,h5,h6,h7,h8,bind,Except.bind,pure,Except.pure] at h
                  subst h
                  simp only at hb ⊢
                  rw [hb] at h4
                  exact writeBankOf_attached prof banks b h4

/-- **What a run reads**: the switch's value and the profile's text. Off is `none` (nothing else is read); on is the wiring, or the one line that refuses the run. -/
def ofEnv (flag prof : Option String) : Except String (Option Wiring) :=
  match switchOf flag with
  | none => .error (usageSay flag)
  | some false => .ok none
  | some true =>
    match prof with
    | none => .error noProfileText
    | some t =>
      match Json.parse t with
      | .error _ => .error notJsonText
      | .ok j => (wiringOf j).map some

/-- Off reads nothing: the profile is not even looked at, whatever it is. -/
theorem ofEnv_off (prof : Option String) : ofEnv none prof = .ok none ∧ ofEnv (some "0") prof = .ok none ∧ ofEnv (some "") prof = .ok none := ⟨rfl, rfl, rfl⟩

theorem ofEnv_on_missing : ofEnv (some "1") none = .error noProfileText := rfl

theorem ofEnv_bad_json (t e : String) (h : Json.parse t = .error e) : ofEnv (some "1") (some t) = .error notJsonText := by
  simp [ofEnv, switchOf, h]

theorem ofEnv_refused (v : String) (h : v ≠ "" ∧ v ≠ "0" ∧ v ≠ "1") (prof : Option String) : ofEnv (some v) prof = .error (usageSay (some v)) := by
  have : switchOf (some v) = none := by
    unfold switchOf; split <;> simp_all
  simp [ofEnv, this]

/-! ## When, and what goes first -/

/-- **Recall due**: the wiring, when its switch is on and a bank is attached and the moment is a commission or a round (`MemoryPlan.recallDue`); nothing otherwise. -/
def due (w : Option Wiring) (m : Moment) : Option Wiring := w.filter fun w => recallDue w.config m

theorem due_off (m : Moment) : due none m = none := rfl

theorem due_no_scopes (w : Wiring) (m : Moment) (h : w.config.banks = []) : due (some w) m = none := by
  have : recallDue w.config m = false := by cases m <;> simp [recallDue, h]
  simp [due, this]

theorem due_call (w : Option Wiring) : due w .call = none := by
  cases w <;> simp [due, recallDue]

/-- **A recall happens exactly when the plan says**: a wiring that is on, with banks, at a commission or a round. -/
theorem due_iff (w : Option Wiring) (m : Moment) (x : Wiring) : due w m = some x ↔ w = some x ∧ recallDue x.config m = true := by
  cases w with
  | none => simp [due]
  | some y =>
    by_cases hd : recallDue y.config m = true
    · simp only [due, Option.filter_some, hd, ite_true, Option.some.injEq]
      constructor
      · intro h; subst h; exact ⟨rfl, hd⟩
      · rintro ⟨h, _⟩; exact h
    · have hd' : recallDue y.config m = false := by simpa using hd
      simp only [due, Option.filter_some, hd', Bool.false_eq_true, ite_false, reduceCtorEq, false_iff]
      rintro ⟨h, h2⟩
      have := Option.some.inj h
      subst this
      exact hd h2

/-- The words of a recall, said once on standard error: the outcome, never a record's text. A bank the provider does not know is LOUD (slice 8b): the provider says `scope` with a `detail` (`unknown bank: <name>`), and the line carries it (`Reason.say`), so a mistyped bank in a profile is named. -/
def say : MemoryWire.Outcome → String
  | .found rs => s!"[memory] recalled {rs.length} record(s) before the first call"
  | .empty => "[memory] nothing relevant held"
  | .unavailable r => s!"[memory] not consulted: {r.say}"

/-- The kind of the journal record a recall that was not consulted leaves (an agent's own record: queue readers and `rebuild` pick their own kinds, so it is invisible to them): `{"reason": word}`, and `"detail"` when the provider gave one. -/
def unavailableKind : String := "memory.unavailable"

/-- The record of a recall that was not consulted, with its typed reason. -/
def unavailableRec (r : MemoryWire.Reason) : Entry := .record unavailableKind (Json.mkObj r.fields).compress

/-- The record a recall leaves besides its block: only a failure is journaled loudly, and the reason is the typed one. -/
def failureRec : MemoryWire.Outcome → Option Entry
  | .unavailable r => some (unavailableRec r)
  | _ => none

/-- The event of a stored block: the machine's `memoryReply` with the read's key and the stored text's handle and size, no inbox id. A payload that is not a stored text has none (the store always answers one). -/
def front (key : Nat) : Payload → Option (SEvent × Option String)
  | .ref h n => some (.memoryReply key h n, none)
  | .failure _ => none

theorem front_ref (key h n : Nat) : front key (.ref h n) = some (.memoryReply key h n, none) := rfl

/-- **The recall of a commission or a round, as a program over its effects** (the shape of `MemoryRun.ask`): when a recall is due, connect to the provider, ask it for the message (`MemoryRun.ask` over `MemoryPlan.lookups`), say what came of it, store the block
the plan renders (`MemoryPlan.inject`: the admitted text; the store journals it first) and answer the event that delivers it. The interpreter supplies the four effects (`connect`, `store`, `say`, `note`: the record of a failure) and nothing else: when nothing is due NONE of them runs
(`recallBlock_off`), and which requests go out, what a failed call is and what the block says are the spec's. -/
def recallBlock {m : Type → Type} [Monad m] (connect : Settings → m (String → m (Except String String))) (store : String → m Payload) (say' : String → m Unit) (note : Entry → m Unit)
    (cap : Nat) (w : Option Wiring) (mo : Moment) (msg : String) (key : Nat) : m (Option (SEvent × Option String)) :=
  match due w mo with
  | none => pure none
  | some x => do
    let o ← MemoryRun.ask (← connect x.settings) x.config (MemoryPlan.lookups x.config msg)
    say' (say o)
    match failureRec o with
    | some e => note e
    | none => pure ()
    pure (front key (← store (MemoryPlan.inject cap o)))

/-- **Nothing due, nothing performed**: whatever the effects, a recall that is not due answers none and runs none of them. -/
theorem recallBlock_off {m : Type → Type} [Monad m] (connect : Settings → m (String → m (Except String String))) (store : String → m Payload) (say' : String → m Unit) (note : Entry → m Unit)
    (cap : Nat) (w : Option Wiring) (mo : Moment) (msg : String) (key : Nat) (h : due w mo = none) :
    recallBlock connect store say' note cap w mo msg key = pure none := by
  simp [recallBlock, h]

/-- The first queue of a run: the recall's event, when there is one, then the commission's own delivery (`CoreMainRead.startQueue`). -/
def startQueueOf (blk : Option (SEvent × Option String)) (first : Payload) : List (SEvent × Option String) :=
  blk.toList ++ CoreMainRead.startQueue first

/-- A round's queue: the recall's event, when there is one, then the round's delivery. -/
def contQueueOf (blk : Option (SEvent × Option String)) (q : List (SEvent × Option String)) : List (SEvent × Option String) := blk.toList ++ q

/-- **Off is today, for a commission**: with nothing recalled the first queue is exactly today's. -/
theorem startQueueOf_none (first : Payload) : startQueueOf none first = CoreMainRead.startQueue first := rfl

/-- **Off is today, for a round**: with nothing recalled the round's queue is exactly today's. -/
theorem contQueueOf_none (q : List (SEvent × Option String)) : contQueueOf none q = q := rfl

/-- **The recalled block is first**: the memory event is the queue's head, the commission's delivery follows, and there is nothing else. -/
theorem startQueueOf_some (key h n : Nat) (first : Payload) :
    startQueueOf (front key (.ref h n)) first = [(.memoryReply key h n, none), (.deliver .owner ⟨1, first⟩, none)] := rfl

/-- **The memory event's step performs nothing but its record**: no model call, no tool, no report. The journal therefore holds the recalled block (as this event, with the text stored before it) before the first model call, which only
the delivery behind it can issue; the agent takes the block into its context and nothing else changes. -/
theorem wired_first_step (p : Profile) (t : Turn) (k h n : Nat) (q : List (SEvent × Option String)) :
    hostStep p { turn := t, queue := (.memoryReply k h n, none) :: q } [] =
      some ({ turn := { t with agent := t.agent.remember h n }, queue := q }, [HostAct.record (.memoryReply k h n) none]) := by
  simp [hostStep, hostTurn, turnStep, actsOf]

/-- Non-vacuity: the wired queue's first step for a fresh agent. -/
example (p : Profile) : (hostStep p { turn := CoreMainRead.startTurn p, queue := startQueueOf (front 0 (.ref 2 5)) (.ref 1 4) } []).isSome = true := by
  simp [startQueueOf_some, wired_first_step]

/-- The words: a few outcomes. -/
example : say .empty = "[memory] nothing relevant held" ∧ say (.unavailable .transport) = "[memory] not consulted: transport" := ⟨rfl, rfl⟩
/-- A mistyped bank: the provider's `scope` and its detail are in the line and in the record's fields; a reply without detail is the line and the fields of before. -/
example : say (.unavailable ⟨.scope, "unknown bank: nope"⟩) = "[memory] not consulted: scope: unknown bank: nope" := by decide +kernel
example : (MemoryWire.Reason.fields ⟨.scope, "unknown bank: nope"⟩).map Prod.fst = ["reason", "detail"] := by decide +kernel
example : (MemoryWire.Reason.fields .scope).map Prod.fst = ["reason"] := by decide +kernel

/-- **A failed recall is journaled, a successful one is not** (its block is the record): the reason of the record is the outcome's own. -/
theorem failureRec_some (o : MemoryWire.Outcome) (e : Entry) (h : failureRec o = some e) : ∃ r, o = .unavailable r ∧ e = unavailableRec r := by
  cases o <;> simp [failureRec] at h
  rename_i r; exact ⟨r, rfl, h.symm⟩

theorem failureRec_ok (rs : List MemoryWire.Record) : failureRec (.found rs) = none ∧ failureRec .empty = none := ⟨rfl, rfl⟩

/-! ## Attacks and witnesses (each must hold) -/

private def goodProf : Json := Json.mkObj [(MemoryRun.urlKey, "http://p/memory"), (MemoryRun.tokenEnvKey, "T"), (MemoryRun.timeoutKey, Json.num 5000), (banksKey, Json.arr #["b1", "b2"]), (zdrKey, Json.bool false)]

-- a good profile: the three settings, the banks, the stated ZDR
example : (wiringOf goodProf).map (fun w => (w.settings, w.config.banks, w.config.zdr, w.config.on)) = .ok (⟨"http://p/memory", "T", 5000⟩, ["b1", "b2"], false, true) := by decide +kernel
-- ZDR has no default; banks have none
example : (wiringOf (Json.mkObj [(MemoryRun.urlKey, "u"), (MemoryRun.tokenEnvKey, "T"), (MemoryRun.timeoutKey, Json.num 5), (banksKey, Json.arr #[])])).map (fun w => w.config.on) = .error (missingText zdrKey) := by decide +kernel
example : (wiringOf (Json.mkObj [(MemoryRun.urlKey, "u"), (MemoryRun.tokenEnvKey, "T"), (MemoryRun.timeoutKey, Json.num 5), (zdrKey, Json.bool true)])).map (fun w => w.config.on) = .error (missingText banksKey) := by decide +kernel
-- an empty bank is no bank; a bank that is a number is wrong
example : (wiringOf (Json.mkObj [(MemoryRun.urlKey, "u"), (MemoryRun.tokenEnvKey, "T"), (MemoryRun.timeoutKey, Json.num 5), (banksKey, Json.arr #[""]), (zdrKey, Json.bool true)])).map (fun w => w.config.on)
    = .error (badText banksKey "a list of non-empty texts") := by decide +kernel
-- the switch off or the value outside the set
example : switchOf none = some false ∧ switchOf (some "1") = some true ∧ switchOf (some "yes") = none := by decide
-- a recall is due at a commission and a round when on with banks; never at a call, never with no bank
example (w : Wiring) (h : wiringOf goodProf = .ok w) : (due (some w) .commission).isSome = true ∧ (due (some w) .round).isSome = true ∧ due (some w) .call = none := by
  have hb : w.config.banks = ["b1", "b2"] := by
    have := congrArg (Except.map (fun w : Wiring => w.config.banks)) h
    have e : (wiringOf goodProf).map (fun w : Wiring => w.config.banks) = .ok ["b1", "b2"] := by decide +kernel
    rw [e] at this; simpa [Except.map] using this.symm
  have hon : w.config.on = true := by
    have := congrArg (Except.map (fun w : Wiring => w.config.on)) h
    have e : (wiringOf goodProf).map (fun w : Wiring => w.config.on) = .ok true := by decide +kernel
    rw [e] at this; simpa [Except.map] using this.symm
  refine ⟨?_, ?_, due_call _⟩ <;> simp [due, recallDue, hb, hon]

/-! ## The pool's profile (slice 10: `MemoryBanks`, `WorkPlan.memoryMembersOf`)

The pool hands a worker `LUNG_MEMORY=1` and `LUNG_MEMORY_PROFILE=<object>` built from the host profile's `memory` object (`MemoryBanks.profileJson`). The keys and the variables it writes are the ones this module reads, and the
agent accepts the object it builds, with the banks, the ZDR flag and the write bank the rule derived. -/

theorem banks_keys_agree :
    MemoryBanks.urlKey = MemoryRun.urlKey ∧ MemoryBanks.tokenEnvKey = MemoryRun.tokenEnvKey ∧ MemoryBanks.timeoutKey = MemoryRun.timeoutKey ∧
    MemoryBanks.banksKey = banksKey ∧ MemoryBanks.zdrKey = zdrKey ∧ MemoryBanks.writeBankKey = writeBankKey ∧
    MemoryBanks.toolsKey = toolsKey ∧ MemoryBanks.staticDocsKey = staticDocsKey ∧ MemoryBanks.dynamicDocsKey = dynamicDocsKey ∧
    MemoryBanks.switchVar = var ∧ MemoryBanks.profileVar = profileVar := ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- **The agent accepts what the pool builds** (witnesses): the documented rule (with and without a deadline and an identity bank) and the S10 capability rules (`witnessRecallOnly`, `witnessAutoRetainOnly`, plus full-capability) give a wiring whose settings, banks, ZDR flag, write bank, and parsed `memory_tools` (`toolsOf`) are the rule's, and whose write bank (when enabled) is the domain bank. -/
theorem banks_profile_accepted :
    ((MemoryBanks.attach MemoryBanks.witnessRule "lung").map fun a =>
        let j := MemoryBanks.profileJson MemoryBanks.witnessRule a
        ((wiringOf j).bind fun w => (toolsOf j).map fun ts => (w.settings, w.config.banks, w.config.zdr, w.config.writeBank, ts)))
      = some (.ok (⟨"http://memory:8080/memory", "MEMORY_TOKEN", 30000⟩, ["lung-class-coder", "lung-domain-lung"], true, some "lung-domain-lung", none)) ∧
    ((MemoryBanks.attach { MemoryBanks.witnessRule with timeoutMs := none, identity := some "cookie", zdr := false } "lung").map fun a =>
        let j := MemoryBanks.profileJson { MemoryBanks.witnessRule with timeoutMs := none, identity := some "cookie", zdr := false } a
        ((wiringOf j).bind fun w => (toolsOf j).map fun ts => (w.settings, w.config.banks, w.config.zdr, w.config.writeBank, ts)))
      = some (.ok (⟨"http://memory:8080/memory", "MEMORY_TOKEN", 30000⟩, ["lung-class-coder", "lung-domain-lung", "cookie"], false, some "lung-domain-lung", none)) ∧
    ((MemoryBanks.attach MemoryBanks.witnessRecallOnly "lung").map fun a =>
        let j := MemoryBanks.profileJson MemoryBanks.witnessRecallOnly a
        ((wiringOf j).bind fun w => (toolsOf j).map fun ts => (w.settings, w.config.banks, w.config.zdr, w.config.writeBank, ts)))
      = some (.ok (⟨"http://memory:8080/memory", "MEMORY_TOKEN", 30000⟩, ["lung-class-coder", "lung-domain-lung"], true, none, some ["search"])) ∧
    ((MemoryBanks.attach MemoryBanks.witnessAutoRetainOnly "lung").map fun a =>
        let j := MemoryBanks.profileJson MemoryBanks.witnessAutoRetainOnly a
        ((wiringOf j).bind fun w => (toolsOf j).map fun ts => (w.settings, w.config.banks, w.config.zdr, w.config.writeBank, ts)))
      = some (.ok (⟨"http://memory:8080/memory", "MEMORY_TOKEN", 30000⟩, ["lung-class-coder", "lung-domain-lung"], true, some "lung-domain-lung", some ["search"])) ∧
    ((MemoryBanks.attach { MemoryBanks.witnessRule with recallOn := some true, retainAuto := some true, retainTool := some true } "lung").map fun a =>
        let j := MemoryBanks.profileJson { MemoryBanks.witnessRule with recallOn := some true, retainAuto := some true, retainTool := some true } a
        ((wiringOf j).bind fun w => (toolsOf j).map fun ts => (w.settings, w.config.banks, w.config.zdr, w.config.writeBank, ts)))
      = some (.ok (⟨"http://memory:8080/memory", "MEMORY_TOKEN", 30000⟩, ["lung-class-coder", "lung-domain-lung"], true, some "lung-domain-lung", some ["search", "retain"])) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · have ha1 : MemoryBanks.attach MemoryBanks.witnessRule "lung" = some ⟨["lung-class-coder", "lung-domain-lung"], "lung-domain-lung"⟩ := by decide +kernel
    rw [ha1]; decide +kernel
  · have ha2 : MemoryBanks.attach { MemoryBanks.witnessRule with timeoutMs := none, identity := some "cookie", zdr := false } "lung" =
        some ⟨["lung-class-coder", "lung-domain-lung", "cookie"], "lung-domain-lung"⟩ := by decide +kernel
    rw [ha2]; decide +kernel
  · have ha3 : MemoryBanks.attach MemoryBanks.witnessRecallOnly "lung" = some ⟨["lung-class-coder", "lung-domain-lung"], "lung-domain-lung"⟩ := by decide +kernel
    rw [ha3]; decide +kernel
  · have ha4 : MemoryBanks.attach MemoryBanks.witnessAutoRetainOnly "lung" = some ⟨["lung-class-coder", "lung-domain-lung"], "lung-domain-lung"⟩ := by decide +kernel
    rw [ha4]; decide +kernel
  · have ha5 : MemoryBanks.attach { MemoryBanks.witnessRule with recallOn := some true, retainAuto := some true, retainTool := some true } "lung" =
        some ⟨["lung-class-coder", "lung-domain-lung"], "lung-domain-lung"⟩ := by decide +kernel
    rw [ha5]; decide +kernel

-- `toolsOf` witnesses: absent is `none`, valid list is `some`, unknown tool name or non-array is refused.
example : toolsOf goodProf = .ok none := by decide +kernel
example : toolsOf (Json.mkObj [(toolsKey, Json.arr #["search"])]) = .ok (some ["search"]) := by decide +kernel
example : toolsOf (Json.mkObj [(toolsKey, Json.arr #["search", "retain"])]) = .ok (some ["search", "retain"]) := by decide +kernel
example : toolsOf (Json.mkObj [(toolsKey, Json.arr #["delete"])]) = .error (badText toolsKey "search, retain or probe_private") := by decide +kernel
example : toolsOf (Json.mkObj [(toolsKey, Json.str "search")]) = .error (badText toolsKey "search, retain or probe_private") := by decide +kernel

/-! ## Judged recall wiring (I-12: `MemoryRecallJudge` + `MemoryPromote.filterRevoked`) -/

/-- Typed configuration for judged recall in `MemoryWiring`: the recall task metadata, judge model,
    threshold setting (`none` = invalid, injects nothing), and active revocation list. -/
structure JudgedRecallConfig where
  task : MemoryRecallJudge.RecallTask
  judgeModel : String
  thresholds : Option MemoryRecallJudge.Thresholds
  revoked : List MemoryPromote.RevokedEntry
  deriving DecidableEq, Repr

/-- Pure filter helper for judged recall: removes revoked `(bank, id)` entries via `MemoryPromote.filterRevoked`
    before applying `MemoryRecallJudge.injectedSet` to the surviving candidates. -/
def judgedRecallFilter (cfg : JudgedRecallConfig) (candidates : List MemoryWire.Record)
    (answers : List MemoryRecallJudge.CandidateAnswer) : List MemoryWire.Record :=
  let active := MemoryPromote.filterRevoked cfg.revoked candidates
  MemoryRecallJudge.injectedSet cfg.thresholds active answers

/-- Pure judged-recall output: `none` when no candidate survives revocation + judging (emitting no `memoryReply`),
    otherwise the admitted text via `MemoryRecallJudge.finalOutcome`. -/
def judgedRecallOutcome (cfg : JudgedRecallConfig) (cap : Nat) (candidates : List MemoryWire.Record)
    (answers : List MemoryRecallJudge.CandidateAnswer) : Option String :=
  MemoryRecallJudge.finalOutcome cap (judgedRecallFilter cfg candidates answers)

/-- **Revoked notes are excluded before recall output**: any candidate matching a `RevokedEntry` in `cfg.revoked`
    never appears in `judgedRecallFilter` (and therefore never enters `judgedRecallOutcome`). -/
theorem judgedRecall_excludes_revoked (cfg : JudgedRecallConfig) (candidates : List MemoryWire.Record)
    (answers : List MemoryRecallJudge.CandidateAnswer) (r : MemoryWire.Record)
    (e : MemoryPromote.RevokedEntry) (he : e ∈ cfg.revoked) (hb : e.bank = r.bank) (hi : e.id = r.id) :
    r ∉ judgedRecallFilter cfg candidates answers := by
  intro hmem
  unfold judgedRecallFilter at hmem
  have hsub : r ∈ MemoryPromote.filterRevoked cfg.revoked candidates :=
    MemoryRecallJudge.injected_subset cfg.thresholds _ answers r hmem
  exact MemoryPromote.revoked_not_candidate cfg.revoked candidates r e he hb hi hsub

/-- Non-vacuity witness: a revoked note with passing judge scores `(900, 50)` is excluded from
    `judgedRecallFilter` and `judgedRecallOutcome`, leaving `none` when no active candidate remains. -/
example :
    let rRev : MemoryWire.Record := ⟨"lung-domain-lung", "id-rev", "stale note", "src-rev", "2026-11-22"⟩
    let rOk : MemoryWire.Record := ⟨"lung-domain-lung", "id-ok", "fresh note", "src-ok", "2026-11-22"⟩
    let cfg : JudgedRecallConfig :=
      { task := ⟨"fix bug", "lung", "engineer"⟩
        judgeModel := "judge-model"
        thresholds := some MemoryRecallJudge.Thresholds.default
        revoked := [⟨"lung-domain-lung", "id-rev"⟩] }
    let ans : List MemoryRecallJudge.CandidateAnswer := [⟨.answer 900, .answer 50⟩]
    judgedRecallFilter cfg [rRev] ans = [] ∧
      judgedRecallOutcome cfg 4096 [rRev] ans = none ∧
      judgedRecallFilter cfg [rRev, rOk] ans = [rOk] := by
  decide +kernel

/-- Journal record kind for judged recall (`MemoryRecallJudge.recordJson`). -/
def judgedKind : String := "memory.recall_judged"

/-- Typed judge reply outcome passed to `judgedRecallBlock` from the `Judge` port. -/
structure JudgedReply where
  reply : Option Json
  ms : Nat := 0

/-- Pure `memory.recall_judged` journal `Entry` emission helper: builds `MemoryRecallJudge.recordJson`
    and wraps it in `Entry.record judgedKind ...`. -/
def judgedRec (taskHash : String) (banks : List String) (candidates : List MemoryWire.Record) (handles : List String)
    (answers : List MemoryRecallJudge.CandidateAnswer) (t : Option MemoryRecallJudge.Thresholds)
    (usage : JudgeRun.Usage) (ms : Nat) (status : MemoryRecallJudge.JudgedStatus) : Entry :=
  .record judgedKind (MemoryRecallJudge.recordJson taskHash banks candidates handles answers t usage ms status).compress

/-- Pure handle formatter for out-of-line candidate texts stored as `Payload`s in the journal. -/
def payloadHandle : Payload → String
  | .ref h _ => toString h
  | .failure _ => "failed"

/-- Status of a judged recall step given profile thresholds and whether a judge reply was received. -/
def judgedStatusOf (t : Option MemoryRecallJudge.Thresholds) (reply : Option Json) : MemoryRecallJudge.JudgedStatus :=
  match t, reply with
  | none, _ => .thresholdsInvalid
  | some _, none => .unavailable
  | some _, some _ => .ok

/-- Say line for judged recall: when a recall was unavailable, uses `say (.unavailable r)`; when candidates
    were judged, reports how many survived into the injected block (or nothing relevant). -/
def judgedSay (injected : List MemoryWire.Record) (o : MemoryWire.Outcome) : String :=
  match o with
  | .unavailable r => say (.unavailable r)
  | .empty => say .empty
  | .found _ =>
    if injected.isEmpty then say .empty
    else s!"[memory] recalled {injected.length} judged record(s) before the first call"

/-- **Judged recall of a commission or a round, as a program over its effects** (`MemoryRecallJudge` + `MemoryPromote.filterRevoked`):
    when a recall is due, asks the memory provider (`MemoryRun.ask` over `MemoryPlan.lookups` with `MemoryRecallJudge.taskOf cfg.task`),
    filters revoked entries (`MemoryPromote.filterRevoked`), stores candidate texts out of line (`store`) for the `memory.recall_judged` record,
    asks the judge (`judge` over `MemoryRecallJudge.requestOf cfg.judgeModel cfg.task active`), emits ONE `memory.recall_judged` entry (`note`)
    BEFORE any `memoryReply`, and only emits a `memoryReply` event when `judgedRecallOutcome` produces `some block` (`finalOutcome [] = none`).
    When nothing is due (`due w mo = none`), NONE of the effects run (`judgedRecallBlock_off`). -/
def judgedRecallBlock {m : Type → Type} [Monad m]
    (connect : Settings → m (String → m (Except String String)))
    (judge : JudgeWire.Request → m JudgedReply)
    (store : String → m Payload)
    (say' : String → m Unit)
    (note : Entry → m Unit)
    (hashText : String → String)
    (cfg : JudgedRecallConfig) (cap : Nat) (w : Option Wiring) (mo : Moment) (key : Nat) :
    m (Option (SEvent × Option String)) :=
  match due w mo with
  | none => pure none
  | some x => do
    let query := MemoryRecallJudge.taskOf cfg.task
    let o ← MemoryRun.ask (← connect x.settings) x.config (MemoryPlan.lookups x.config query)
    match o with
    | .unavailable r =>
      say' (say (.unavailable r))
      note (unavailableRec r)
      pure none
    | .empty =>
      say' (say .empty)
      pure none
    | .found rs =>
      let active := MemoryPromote.filterRevoked cfg.revoked rs
      if active.isEmpty then
        say' (say .empty)
        pure none
      else
        let payloads ← active.mapM (fun r => store r.text)
        let handles := payloads.map payloadHandle
        let jr ← judge (MemoryRecallJudge.requestOf cfg.judgeModel cfg.task active)
        let answers : List MemoryRecallJudge.CandidateAnswer :=
          match jr.reply with
          | none => active.map (fun _ => ⟨.failed, .failed⟩)
          | some rep => MemoryRecallJudge.answersOfReply cfg.judgeModel active rep
        let usage : JudgeRun.Usage :=
          match jr.reply with
          | none => {}
          | some rep => JudgeRun.usageOf rep
        let status := judgedStatusOf cfg.thresholds jr.reply
        let taskHash := hashText query
        note (judgedRec taskHash x.config.banks active handles answers cfg.thresholds usage jr.ms status)
        let injected := MemoryRecallJudge.injectedSet cfg.thresholds active answers
        say' (judgedSay injected o)
        match MemoryRecallJudge.finalOutcome cap injected with
        | none => pure none
        | some block => pure (front key (← store block))

/-- **Nothing due, nothing performed**: whatever the effects, a judged recall that is not due answers `none` and runs none of them. -/
theorem judgedRecallBlock_off {m : Type → Type} [Monad m]
    (connect : Settings → m (String → m (Except String String)))
    (judge : JudgeWire.Request → m JudgedReply)
    (store : String → m Payload)
    (say' : String → m Unit)
    (note : Entry → m Unit)
    (hashText : String → String)
    (cfg : JudgedRecallConfig) (cap : Nat) (w : Option Wiring) (mo : Moment) (key : Nat)
    (h : due w mo = none) :
    judgedRecallBlock connect judge store say' note hashText cfg cap w mo key = pure none := by
  simp [judgedRecallBlock, h]

/-- **Unavailable judge or invalid thresholds inject nothing**: `judgedSay [] (.found rs)` is `say .empty`
    and `judgedStatusOf` distinguishes `thresholdsInvalid` from `unavailable`. -/
theorem judgedStatusOf_invalid (reply : Option Json) :
    judgedStatusOf none reply = .thresholdsInvalid := rfl

theorem judgedStatusOf_unavailable (th : MemoryRecallJudge.Thresholds) :
    judgedStatusOf (some th) none = .unavailable := rfl

/-- Non-vacuity witnesses for `judgedRec`, `judgedStatusOf`, `judgedSay`, and `judgedRecallBlock_off`. -/
example :
    let rOk : MemoryWire.Record := ⟨"lung-domain-lung", "id-ok", "fresh note", "src-ok", "2026-11-22"⟩
    let ans : List MemoryRecallJudge.CandidateAnswer := [⟨.answer 900, .answer 50⟩]
    let e := judgedRec "thash" ["lung-domain-lung"] [rOk] ["7"] ans (some MemoryRecallJudge.Thresholds.default) {} 12 .ok
    (match e with | .record k _ => k == judgedKind | _ => false) = true ∧
      judgedStatusOf none (some Json.null) = .thresholdsInvalid ∧
      judgedStatusOf (some MemoryRecallJudge.Thresholds.default) none = .unavailable ∧
      judgedSay [] (.found [rOk]) = say .empty := by
  decide +kernel


/-! ## Zero-Disk Docs hydration (I-23: `static_docs` head and `dynamic_docs` tail)

Profile-level `static_docs` (hydrated once at run start into the KV prefix-cached head) and `dynamic_docs`
(hydrated per-turn into the tail) as pure total functions over typed profile fields and `MemoryWire.DocRequest`/
`DocGetReply`.

* **When due**: `staticDocsDue` fires only at `.commission` when `staticDocs` is non-empty and `banks` is non-empty;
  `dynamicDocsDue` fires at `.commission` or `.round` when `dynamicDocs` is non-empty and `banks` is non-empty;
  neither fires at `.call`, when `Wiring` is `none`, or when the doc list is absent/empty.
* **Off is today** (`hydrateStartQueue_none`, `hydrateContQueue_none`): when no static/dynamic doc events exist,
  the queue is byte-for-byte identical to `startQueueOf` / `contQueueOf`.
* **Head/tail ordering for KV prefix-cache coherence**: `staticDocs` precedes `dynamicDocs`, then recall and delivery (`hydrateStartQueue_order`, `hydrateContQueue_order`). Static docs stay fixed at the prefix of the context;
  dynamic docs are appended at the tail per turn without mutating the cached head.
* **Fail-closed scope & ZDR** (`docGetRequests_scoped`, `docGetSettle_safe`): every `DocRequest.docGet` targets
  attached banks only, and every settled `DocRecord` passes `MemoryWire.settleDocGet` (ZDR attestation + scope check). -/

/-- Whether `static_docs` hydration is due at `mo`: only at `.commission`, when `w` is `some x`, `x.config.on`,
    `x.config.banks` is non-empty, and `docs.staticDocs` is `some ds` with `ds ≠ []`. -/
def staticDocsDue (w : Option Wiring) (docs : DocHydrationConfig) (mo : Moment) : Option (Wiring × List String) :=
  match w, mo with
  | some x, .commission =>
    match docs.staticDocs with
    | some ds => if x.config.on && !x.config.banks.isEmpty && !ds.isEmpty then some (x, ds) else none
    | none => none
  | _, _ => none

/-- Whether `dynamic_docs` hydration is due at `mo`: at `.commission` or `.round` (never `.call`), when `w` is `some x`,
    `x.config.on`, `x.config.banks` is non-empty, and `docs.dynamicDocs` is `some ds` with `ds ≠ []`. -/
def dynamicDocsDue (w : Option Wiring) (docs : DocHydrationConfig) (mo : Moment) : Option (Wiring × List String) :=
  match w, mo with
  | some x, .commission | some x, .round =>
    match docs.dynamicDocs with
    | some ds => if x.config.on && !x.config.banks.isEmpty && !ds.isEmpty then some (x, ds) else none
    | none => none
  | _, _ => none

theorem staticDocsDue_off (docs : DocHydrationConfig) (mo : Moment) : staticDocsDue none docs mo = none := by
  cases mo <;> rfl

theorem dynamicDocsDue_off (docs : DocHydrationConfig) (mo : Moment) : dynamicDocsDue none docs mo = none := by
  cases mo <;> rfl

theorem staticDocsDue_call (w : Option Wiring) (docs : DocHydrationConfig) : staticDocsDue w docs .call = none := by
  cases w <;> rfl

theorem dynamicDocsDue_call (w : Option Wiring) (docs : DocHydrationConfig) : dynamicDocsDue w docs .call = none := by
  cases w <;> rfl

theorem staticDocsDue_round (w : Option Wiring) (docs : DocHydrationConfig) : staticDocsDue w docs .round = none := by
  cases w <;> rfl

theorem staticDocsDue_absent (w : Wiring) (docs : DocHydrationConfig) (mo : Moment)
    (h : docs.staticDocs = none ∨ docs.staticDocs = some []) :
    staticDocsDue (some w) docs mo = none := by
  rcases h with h | h <;> cases mo <;> simp [staticDocsDue, h]

theorem dynamicDocsDue_absent (w : Wiring) (docs : DocHydrationConfig) (mo : Moment)
    (h : docs.dynamicDocs = none ∨ docs.dynamicDocs = some []) :
    dynamicDocsDue (some w) docs mo = none := by
  rcases h with h | h <;> cases mo <;> simp [dynamicDocsDue, h]

/-- Build `DocRequest.docGet` requests for each `(bank, path)` pair across attached banks and doc paths,
    preserving deterministic bank-major then path order. -/
def docGetRequests (banks : List String) (paths : List String) : List MemoryWire.DocRequest :=
  banks.flatMap fun b => paths.map fun p => MemoryWire.DocRequest.docGet b p none

/-- Every generated `docGet` request is permitted within `banks` (fail-closed scope). -/
theorem docGetRequests_scoped (banks paths : List String) :
    ∀ q ∈ docGetRequests banks paths, q.permitted banks = true := by
  intro q hq
  simp only [docGetRequests, List.mem_flatMap, List.mem_map] at hq
  obtain ⟨b, hb, p, _, rfl⟩ := hq
  simp [MemoryWire.DocRequest.permitted, hb]

/-- Settle a list of `DocGetReply` values through `MemoryWire.settleDocGet` (enforcing ZDR and scope) and collect
    surviving `DocRecord`s; any `unavailable` reply is returned as `Except.error r` (first failure wins), while
    `notFound` is skipped cleanly. -/
private def settleDocStep (zdr : Bool) (banks : List String)
    (acc : Except MemoryWire.Reason (List MemoryWire.DocRecord))
    (rep : MemoryWire.DocGetReply) : Except MemoryWire.Reason (List MemoryWire.DocRecord) :=
  match acc with
  | .error r => .error r
  | .ok ds =>
    match MemoryWire.settleDocGet zdr banks rep with
    | .found d => .ok (ds ++ [d])
    | .notFound => .ok ds
    | .unavailable r => .error r

def settleDocGets (zdr : Bool) (banks : List String) (reps : List MemoryWire.DocGetReply) :
    Except MemoryWire.Reason (List MemoryWire.DocRecord) :=
  reps.foldl (settleDocStep zdr banks) (.ok [])

private theorem foldl_settleDocGets_error (zdr : Bool) (banks : List String) (reps : List MemoryWire.DocGetReply)
    (r : MemoryWire.Reason) :
    reps.foldl (settleDocStep zdr banks) (.error r) = .error r := by
  induction reps with
  | nil => rfl
  | cons rep rest ih => exact ih

private theorem foldl_settleDocGets_safe (zdr : Bool) (banks : List String) (reps : List MemoryWire.DocGetReply)
    (init ds : List MemoryWire.DocRecord)
    (hinit : ∀ d ∈ init, d.bank ∈ banks)
    (h : reps.foldl (settleDocStep zdr banks) (.ok init) = .ok ds) :
    ∀ d ∈ ds, d.bank ∈ banks := by
  induction reps generalizing init with
  | nil =>
    simp only [List.foldl_nil, Except.ok.injEq] at h
    subst h; exact hinit
  | cons rep rest ih =>
    simp only [List.foldl_cons, settleDocStep] at h
    cases hs : MemoryWire.settleDocGet zdr banks rep with
    | unavailable r =>
      rw [hs] at h
      change rest.foldl (settleDocStep zdr banks) (.error r) = .ok ds at h
      rw [foldl_settleDocGets_error] at h
      cases h
    | notFound =>
      rw [hs] at h
      exact ih init hinit h
    | found d =>
      rw [hs] at h
      have hd : d.bank ∈ banks := (MemoryWire.settleDocGet_found_safe zdr banks rep d hs).2.2
      apply ih (init ++ [d]) _ h
      intro x hx
      simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with hx | rfl
      · exact hinit x hx
      · exact hd

/-- **Scope and ZDR safety of doc hydration**: every `DocRecord` surviving `settleDocGets` belongs to an attached bank
    (and passed ZDR attestation in `MemoryWire.settleDocGet`). -/
theorem settleDocGets_scoped (zdr : Bool) (banks : List String) (reps : List MemoryWire.DocGetReply)
    (ds : List MemoryWire.DocRecord) (h : settleDocGets zdr banks reps = .ok ds) :
    ∀ d ∈ ds, d.bank ∈ banks :=
  foldl_settleDocGets_safe zdr banks reps [] ds (fun _ hx => by cases hx) h

/-- Render hydrated `DocRecord`s through quotation fencing (`MemoryWire.renderDocs`) and admission (`MemoryPlan.door`). -/
def renderHydratedDocs (cap : Nat) (ds : List MemoryWire.DocRecord) : Option String :=
  if ds.isEmpty then none else some (MemoryPlan.door cap (MemoryWire.renderDocs ds))

theorem renderHydratedDocs_empty (cap : Nat) : renderHydratedDocs cap [] = none := rfl

/-- A missing read is not a retraction. Report only requested identifiers, never
    content or error text supplied by an unavailable or out-of-scope provider. -/
def refreshNotice (reqs : List MemoryWire.DocRequest) (status : String) : String :=
  let ids := (Json.arr (reqs.map MemoryWire.DocRequest.toJson).toArray).compress
  String.ofList (MemoryWire.joinLines (MemoryWire.openLine ::
    (MemoryWire.quote s!"Dynamic document refresh: {status}. Earlier copies are historical, not current evidence. Requests: {ids}" ++ [MemoryWire.closeLine])))

/-- Preserve static and complete hydration. A partial refresh names the missing
    requests before the surviving documents. A failed batch refreshes nothing. -/
def hydrationContext (phase : String) (cap : Nat) (reqs : List MemoryWire.DocRequest)
    (res : Except MemoryWire.Reason (List MemoryWire.DocRecord)) : Option String :=
  match res with
  | .error _ => if phase = dynamicDocsKey then
      some (MemoryPlan.door cap (refreshNotice reqs "unavailable")) else none
  | .ok ds =>
    let missing := reqs.filter fun
      | .docGet b p _ => !ds.any fun d => d.bank == b && d.path == p
      | _ => false
    if phase = dynamicDocsKey ∧ !missing.isEmpty then
      let found := if ds.isEmpty then "" else "\n" ++ MemoryWire.renderDocs ds
      some (MemoryPlan.door cap (refreshNotice missing "not found" ++ found))
    else renderHydratedDocs cap ds

theorem failed_refresh_context (cap : Nat) (reqs : List MemoryWire.DocRequest) (r : MemoryWire.Reason) :
    hydrationContext dynamicDocsKey cap reqs (.error r) =
      some (MemoryPlan.door cap (refreshNotice reqs "unavailable")) := by simp [hydrationContext]

theorem absent_refresh_context (cap : Nat) (b p : String) :
    hydrationContext dynamicDocsKey cap [.docGet b p] (.ok []) =
      some (MemoryPlan.door cap (refreshNotice [.docGet b p] "not found")) := by
  simp [hydrationContext]

/-- Journal record kind for doc hydration failure (`static_docs` or `dynamic_docs`). -/
def docUnavailableKind : String := "memory.doc_unavailable"

/-- Journal record for an unavailable doc hydration. -/
def docUnavailableRec (phase : String) (r : MemoryWire.Reason) : Entry :=
  .record docUnavailableKind (Json.mkObj ([("phase", .str phase)] ++ r.fields)).compress

/-- Say line for doc hydration outcomes. -/
def docHydrationSay (phase : String) : Except MemoryWire.Reason (List MemoryWire.DocRecord) → String
  | .ok [] => s!"[memory] {phase}: no documents found"
  | .ok ds => s!"[memory] {phase}: hydrated {ds.length} document(s)"
  | .error r => s!"[memory] {phase}: not consulted: {r.say}"

/-- Hydrate a list of doc paths (`static_docs` or `dynamic_docs`) over effects, returning `some (.memoryReply key h n, none)`
    for admitted documents or a dynamic refresh notice. Nothing due performs no effects. -/
def hydrateDocsBlock {m : Type → Type} [Monad m]
    (connect : Settings → m (String → m (Except String String)))
    (store : String → m Payload)
    (say' : String → m Unit)
    (note : Entry → m Unit)
    (phase : String)
    (cap : Nat)
    (dueDocs : Option (Wiring × List String))
    (key : Nat) : m (Option (SEvent × Option String)) :=
  match dueDocs with
  | none => pure none
  | some (x, paths) => do
    let post ← connect x.settings
    let reqs := docGetRequests x.config.banks paths
    let reps ← reqs.mapM fun q => do
      match ← post q.toJson.compress with
      | .ok body =>
        match Json.parse body with
        | .ok j => pure ((MemoryWire.decodeDocGet j).forRequest q)
        | .error _ => pure ⟨.unavailable .malformed, .unattested, none⟩
      | .error e => pure ⟨.unavailable (MemoryRun.reasonOfError e), .unattested, none⟩
    let res := settleDocGets x.config.zdr x.config.banks reps
    say' (docHydrationSay phase res)
    if let .error r := res then note (docUnavailableRec phase r)
    match hydrationContext phase cap reqs res with
    | none => pure none
    | some txt => pure (front key (← store txt))

/-- **Nothing due, nothing performed** for `hydrateDocsBlock`: when `dueDocs = none`, no effect runs. -/
theorem hydrateDocsBlock_off {m : Type → Type} [Monad m]
    (connect : Settings → m (String → m (Except String String)))
    (store : String → m Payload)
    (say' : String → m Unit)
    (note : Entry → m Unit)
    (phase : String) (cap : Nat) (key : Nat) :
    hydrateDocsBlock connect store say' note phase cap none key = pure none := rfl

/-- Commission queue with optional `static_docs` head (before recall and brief for KV prefix-cache coherence)
    and current documents before recall and brief. -/
def hydrateStartQueue (staticHead : Option (SEvent × Option String)) (recallBlk : Option (SEvent × Option String))
    (dynamicTail : Option (SEvent × Option String)) (first : Payload) : List (SEvent × Option String) :=
  CoreMainRead.contextQueue staticHead dynamicTail (startQueueOf recallBlk first)

/-- Round queue with refreshed documents before recall and round delivery, preserving the
    prefix-cached head unchanged across turns. -/
def hydrateContQueue (recallBlk : Option (SEvent × Option String)) (dynamicTail : Option (SEvent × Option String))
    (q : List (SEvent × Option String)) : List (SEvent × Option String) :=
  CoreMainRead.contextQueue none dynamicTail (contQueueOf recallBlk q)

/-- **Off is today for `hydrateStartQueue`**: with no static/dynamic docs, the queue equals `startQueueOf`. -/
theorem hydrateStartQueue_none (recallBlk : Option (SEvent × Option String)) (first : Payload) :
    hydrateStartQueue none recallBlk none first = startQueueOf recallBlk first := by
  exact CoreMainRead.contextQueue_off _

/-- **Off is today for `hydrateContQueue`**: with no dynamic docs, the queue equals `contQueueOf`. -/
theorem hydrateContQueue_none (recallBlk : Option (SEvent × Option String)) (q : List (SEvent × Option String)) :
    hydrateContQueue recallBlk none q = contQueueOf recallBlk q := by
  exact CoreMainRead.contextQueue_off _

/-- **KV prefix-cache head/tail ordering**: when `staticHead` and `dynamicTail` are present at commission,
    the fixed head and refreshed context precede recall and the commission's delivery. -/
theorem hydrateStartQueue_order (sh rc dt : SEvent × Option String) (first : Payload) :
    hydrateStartQueue (some sh) (some rc) (some dt) first =
      [sh, dt, rc, (.deliver .owner ⟨1, first⟩, none)] := rfl

/-- **Per-turn tail ordering**: in a follow-up round, `dynamicTail` precedes the round's recall and delivery,
    leaving all earlier prefix events untouched. -/
theorem hydrateContQueue_order (rc dt : SEvent × Option String) (q : List (SEvent × Option String)) :
    hydrateContQueue (some rc) (some dt) q = dt :: rc :: q := rfl

/-! ### I-23 Doc hydration witnesses -/

private def docProfWithDocs : Json :=
  Json.mkObj [
    (MemoryRun.urlKey, "http://p/memory"),
    (MemoryRun.tokenEnvKey, "T"),
    (MemoryRun.timeoutKey, Json.num 5000),
    (banksKey, Json.arr #["b1"]),
    (zdrKey, Json.bool true),
    (staticDocsKey, Json.arr #["AGENTS.md", "docs/arch.md"]),
    (dynamicDocsKey, Json.arr #["STATUS.md"])
  ]

example : docHydrationOf docProfWithDocs =
    .ok ⟨some ["AGENTS.md", "docs/arch.md"], some ["STATUS.md"]⟩ := by decide +kernel

example : docHydrationOf goodProf = .ok ⟨none, none⟩ := by decide +kernel

example : (wiringOf (Json.mkObj [(MemoryRun.urlKey, "u"), (MemoryRun.tokenEnvKey, "T"), (banksKey, Json.arr #["b1"]), (zdrKey, Json.bool true), (staticDocsKey, Json.arr #[""])])).map (fun w => w.config.on) =
    .error (badText staticDocsKey "a list of non-empty texts") := by decide +kernel

example : (wiringOf (Json.mkObj [(MemoryRun.urlKey, "u"), (MemoryRun.tokenEnvKey, "T"), (banksKey, Json.arr #["b1"]), (zdrKey, Json.bool true), (dynamicDocsKey, Json.str "bad")])).map (fun w => w.config.on) =
    .error (badText dynamicDocsKey "a list of non-empty texts") := by decide +kernel

-- `MemoryBanks` -> `MemoryWiring` round-trip with `static_docs` and `dynamic_docs`
example :
    let r : MemoryBanks.Rule :=
      { MemoryBanks.witnessRule with
        staticDocs := some ["AGENTS.md", "docs/spec.md"]
        dynamicDocs := some ["STATUS.md"] }
    ((MemoryBanks.attach r "lung").map fun a =>
      let j := MemoryBanks.profileJson r a
      ((wiringOf j).bind fun _ => docHydrationOf j)) =
    some (.ok ⟨some ["AGENTS.md", "docs/spec.md"], some ["STATUS.md"]⟩) := by
  have ha : MemoryBanks.attach
      { MemoryBanks.witnessRule with staticDocs := some ["AGENTS.md", "docs/spec.md"], dynamicDocs := some ["STATUS.md"] }
      "lung" = some ⟨["lung-class-coder", "lung-domain-lung"], "lung-domain-lung"⟩ := by decide +kernel
  simp only [ha, Option.map_some]
  decide +kernel

-- `staticDocsDue` / `dynamicDocsDue` moment gating & `settleDocGets` ZDR/scope enforcement
example :
    let w : Wiring := ⟨⟨"u", "T", 5000⟩, ⟨true, true, ["b1"], some "b1"⟩, none⟩
    let docs : DocHydrationConfig := ⟨some ["AGENTS.md"], some ["STATUS.md"]⟩
    (staticDocsDue (some w) docs .commission).isSome = true ∧
    staticDocsDue (some w) docs .round = none ∧
    staticDocsDue (some w) docs .call = none ∧
    (dynamicDocsDue (some w) docs .commission).isSome = true ∧
    (dynamicDocsDue (some w) docs .round).isSome = true ∧
    dynamicDocsDue (some w) docs .call = none := by decide +kernel

example :
    let d1 : MemoryWire.DocRecord := ⟨"b1", "AGENTS.md", 1, "rules", "2026-12-01", "agent", {}⟩
    let dForeign : MemoryWire.DocRecord := ⟨"other", "AGENTS.md", 1, "rules", "2026-12-01", "agent", {}⟩
    settleDocGets true ["b1"] [⟨.found d1, .attested, none⟩, ⟨.notFound, .attested, none⟩] = .ok [d1] ∧
    settleDocGets true ["b1"] [⟨.found d1, .unattested, none⟩] = .error .retention ∧
    settleDocGets true ["b1"] [⟨.found dForeign, .attested, none⟩] = .error .scope := by decide +kernel

end LungSpec.MemoryWiring
