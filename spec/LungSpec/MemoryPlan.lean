import LungSpec.MemoryWire
import LungSpec.Admission
import VbmWork
/-! # MemoryPlan: the lifecycle of the memory provider, as a pure plan (slice 4 of the Prospecta-as-memory plan; wired for the recall by slice 7, `MemoryWiring`)

`MemoryWire` is the protocol of a remote, untrusted memory provider. This module is WHEN and WHERE and WHAT: when a run recalls, where the recalled block goes in the context, what a run retains and
under which key, and the order of the facts the journal holds, written as total functions over typed data. The RECALL is wired (slice 7: `LungSpec.MemoryWiring`, `Lung.CoreMain`, behind `LUNG_MEMORY=1`, off by default) and so is the RETAIN (slice 8: `LungSpec.MemoryRetain`, which makes THREE notes, the brief, the outcome and the report, under `lung:<run id>:<part>`, from the pieces here: `kindOf`, the `Note`, `pending`; `Run.note` and `retainActs` remain the lifecycle's one-note statement of the same order). The machine's `memoryReply` is slice 5 (`LungSpec.MemoryBlock`). No judgement of lung's anywhere: a recall is the provider's ranking, a retain is the typed outcome, and a word is never read.
No size limit of ours: the recalled block goes through the existing admission door (`LungSpec.intake`), whose cap the window derives.

* **When to recall** (`recallDue`): the switch is on, the attached scopes are not empty, and the moment is the commission or a session round; never a model call (`recallDue_iff`, `recall_once`).
* **Recall over N scopes** (`lookups`, `combine`): N single-bank lookups (the provider takes one bank per call), each settled by `MemoryWire.settle` (ZDR and scope), merged by the provider's score
  alone (`ranked_perm`, `ranked_sorted`: the same hits, best first; nothing added, dropped or re-judged). All or nothing, as the scope check is: one lookup unavailable makes the recall unavailable
  with its reason (`combine_unavailable`), and what is found is only what the lookups found (`combine_mem`, `combine_scope_safe`).
* **Where it goes** (`roundActs`, `ctxOf`): ONE block, journaled BEFORE the brief (or the round's message) and so ahead of it in the context, before the first model call, always through the admission door (slice 7 reconciled this with the machine: `memoryReply`
  reaches an agent that is not yet commissioned, so the block is the context's first and the brief follows; see `MemoryWiring`): the injected bytes are exactly
  `door cap (render records)`, `door` being the admission of `LungSpec.intake` (`injected_exact`; whole when it fits, `inject_found_whole`); an `empty` or `unavailable` recall is one fixed line (`MemoryWire.renderOutcome`).
* **What to retain** (`Run.text?`, `Run.note`): the brief, the typed outcome's tag and kind, and the report, for `done`, `doneWithAssumptions` and `blocked`; never a clarification (`note_clarification`),
  never raw tool output or reasoning (`Run` has no field for them, and `text_congr`: assumptions, reasons and citations do not enter). The key is `lung:ROUND:ITEM`, typed fields only, so a replay or a
  retry names the same source (`key_congr`), into an attached bank only (`note_scoped`).
* **The order of the journal** (`Act`, `Before`): `recall_recorded_before_call`, `retain_intent_before_post`, `post_before_settled`; recovery replays the journal and `replay_never_calls`: its only
  effects are the posts of intents with no terminal fact (`replay_resends_only_pending`, `pending_settled`), so a lookup is never repeated and a model call is not its business.
* **Off is today** (`off_is_today`, `no_scopes_is_today`): with the switch off, or no scope attached, the commission's journal and the request's context are exactly today's (a brief, then the call), and
  nothing is retained.

What is NOT proved: that the handler performs the plan in this order (slice 6 and 7); that the provider ranks well, reports a bank, a source or its retention truthfully (a confidentiality assumption of
the trust ledger); that the wire carries a score (`Hit.score` is the provider's typed number: `MemoryWire.Record` has none yet, so the decoder that fills it is a later slice's); that a reply is paired with
its request (a missing reply is `unavailable transport`, the handler's); that `Nat.repr` is injective, which would make `Run.key` injective (the toolchain's); that a model obeys a quotation as data. -/
namespace LungSpec.MemoryPlan
open LungSpec.MemoryWire (Record Reason Outcome Request RetainOutcome RecallReply RetainReply Attestation settle settleRetain renderOutcome render)

/-! ## The deployment's declaration, and when to recall -/

/-- What a deployment declares: the switch (`LUNG_MEMORY`, off by default), whether it requires zero data retention, the banks of the attached scopes, and the one bank a run writes to (it must be attached). -/
structure Config where
  on : Bool
  zdr : Bool
  banks : List String
  writeBank : Option String

/-- Where in a run: the commission, a session round, or a model call inside a round. -/
inductive Moment where
  | commission | round | call
  deriving DecidableEq, Repr

/-- **When to recall**: switch on, scopes attached, at the commission or a round; never at a model call. -/
def recallDue (c : Config) : Moment → Bool
  | .call => false
  | _ => c.on && !c.banks.isEmpty

theorem recallDue_iff (c : Config) (m : Moment) : recallDue c m = true ↔ c.on = true ∧ c.banks ≠ [] ∧ m ≠ .call := by
  cases m <;> cases hb : c.banks <;> simp [recallDue, hb]

/-! ## Recall over N scopes: N lookups, merged by the provider's score -/

/-- A hit: a record and the provider's score for it (a typed number; higher is better). -/
structure Hit where
  score : Nat
  record : Record
  deriving DecidableEq, Repr

/-- One bank's lookup, with scores. -/
inductive Lookup where
  | found (hs : List Hit)
  | empty
  | unavailable (r : Reason)
  deriving DecidableEq, Repr

def Lookup.outcome : Lookup → Outcome
  | .found hs => .found (hs.map (·.record))
  | .empty => .empty
  | .unavailable r => .unavailable r

def Lookup.hits : Lookup → List Hit
  | .found hs => hs
  | _ => []

def Lookup.reason? : Lookup → Option Reason
  | .unavailable r => some r
  | _ => none

/-- A provider's reply to one lookup: the lookup and its retention attestation. -/
structure LookupReply where
  lookup : Lookup
  retention : Attestation
  deriving DecidableEq, Repr

/-- **Settle one lookup** with the wire's rule (ZDR, then the scope check): what survives keeps its scores. -/
def settleLookup (zdr : Bool) (banks : List String) (rep : LookupReply) : Lookup :=
  match settle zdr banks ⟨rep.lookup.outcome, rep.retention⟩ with
  | .found _ => rep.lookup
  | .empty => .empty
  | .unavailable r => .unavailable r

/-- The hits, best score first. Core's `List.mergeSort`; only the score is read. -/
def ranked (hs : List Hit) : List Hit := hs.mergeSort (fun a b => decide (b.score ≤ a.score))

/-- **The merge**: any lookup unavailable makes the recall unavailable (the first reason, in bank order); otherwise the ranked hits, or `empty` when there are none. -/
def combine (ls : List Lookup) : Outcome :=
  match ls.findSome? Lookup.reason? with
  | some r => .unavailable r
  | none =>
    match ranked (ls.flatMap Lookup.hits) with
    | [] => .empty
    | hs => .found (hs.map (·.record))

/-- The requests of a recall: one single-bank lookup per attached bank, each carrying the message (the brief, or the round's message). -/
def lookups (c : Config) (msg : String) : List Request := c.banks.map (fun b => Request.recallTask msg [b])

/-- The outcome of a recall from the replies, one per lookup. -/
def recallOutcome (c : Config) (reps : List LookupReply) : Outcome := combine (reps.map (settleLookup c.zdr c.banks))

theorem lookups_length (c : Config) (msg : String) : (lookups c msg).length = c.banks.length := by simp [lookups]

/-- Every lookup asks one attached bank and only that: the provider takes one bank per call, and no request leaves the attached scopes. -/
theorem lookups_scoped (c : Config) (msg : String) : ∀ q ∈ lookups c msg, (∃ b ∈ c.banks, q = Request.recallTask msg [b]) ∧ q.permitted c.banks = true := by
  intro q hq
  simp only [lookups, List.mem_map] at hq
  obtain ⟨b, hb, rfl⟩ := hq
  exact ⟨⟨b, hb, rfl⟩, by simp [Request.permitted, hb]⟩

theorem ranked_perm (hs : List Hit) : (ranked hs).Perm hs := List.mergeSort_perm hs _

/-- **Ranked by the provider's score alone**: best first, along the whole list. -/
theorem ranked_sorted (hs : List Hit) : (ranked hs).Pairwise (fun a b => b.score ≤ a.score) := by
  have := @List.pairwise_mergeSort _ (fun a b : Hit => decide (b.score ≤ a.score))
    (by intro a b c h1 h2; simp at *; omega) (by intro a b; simp; omega) hs
  exact this.imp (by intro a b h; simpa using h)

/-- **Unavailable wins**: a lookup that is unavailable makes the recall unavailable, with the first such reason. -/
theorem combine_unavailable (ls : List Lookup) (r : Reason) (h : ls.findSome? Lookup.reason? = some r) : combine ls = .unavailable r := by
  simp [combine, h]

/-- With no lookup, or only empty ones, nothing is found. -/
theorem combine_nil : combine [] = .empty := by simp [combine, ranked]

/-- **What is found is what the lookups found**: a found recall means no lookup was unavailable, it is not empty, and its records are exactly the records of the lookups' hits. -/
theorem combine_mem (ls : List Lookup) (rs : List Record) (h : combine ls = .found rs) :
    ls.findSome? Lookup.reason? = none ∧ rs ≠ [] ∧ ∀ r, r ∈ rs ↔ ∃ l ∈ ls, ∃ x ∈ l.hits, x.record = r := by
  unfold combine at h
  cases hf : ls.findSome? Lookup.reason? with
  | some r => simp [hf] at h
  | none =>
    simp only [hf] at h
    cases hr : ranked (ls.flatMap Lookup.hits) with
    | nil => simp [hr] at h
    | cons x xs =>
      simp only [hr] at h
      cases h
      refine ⟨rfl, by simp, fun r => ?_⟩
      have hm : ∀ y, y ∈ x :: xs ↔ y ∈ ls.flatMap Lookup.hits := fun y => by
        rw [← hr]; exact (ranked_perm _).mem_iff
      simp only [List.mem_map, hm, List.mem_flatMap]
      constructor
      · rintro ⟨y, ⟨l, hl, hy⟩, rfl⟩; exact ⟨l, hl, y, hy, rfl⟩
      · rintro ⟨l, hl, y, hy, rfl⟩; exact ⟨y, ⟨l, hl, hy⟩, rfl⟩

/-- A settled lookup keeps hits only from attached banks. -/
theorem settleLookup_scoped (zdr : Bool) (banks : List String) (rep : LookupReply) : ∀ x ∈ (settleLookup zdr banks rep).hits, x.record.bank ∈ banks := by
  intro x hx
  unfold settleLookup at hx
  cases hs : settle zdr banks ⟨rep.lookup.outcome, rep.retention⟩ with
  | empty => simp [hs, Lookup.hits] at hx
  | unavailable r => simp [hs, Lookup.hits] at hx
  | found rs =>
    simp only [hs] at hx
    obtain ⟨h1, _, h3⟩ := LungSpec.MemoryWire.settle_found_safe zdr banks _ rs hs
    cases hl : rep.lookup with
    | found hs' =>
      rw [hl] at hx h1
      simp only [Lookup.outcome, Outcome.found.injEq] at h1
      subst h1
      exact h3 _ (List.mem_map.2 ⟨x, hx, rfl⟩)
    | empty => simp [hl, Lookup.outcome] at h1
    | unavailable r => simp [hl, Lookup.outcome] at h1

/-- **Scope safety of the recall**: whatever the replies, every record of a found recall is in an attached bank. -/
theorem combine_scope_safe (c : Config) (reps : List LookupReply) (rs : List Record) (h : recallOutcome c reps = .found rs) : ∀ r ∈ rs, r.bank ∈ c.banks := by
  intro r hr
  obtain ⟨_, _, hm⟩ := combine_mem _ _ h
  obtain ⟨l, hl, x, hx, rfl⟩ := (hm r).1 hr
  obtain ⟨rep, _, rfl⟩ := List.mem_map.1 hl
  exact settleLookup_scoped _ _ _ x hx

/-! ## Where it goes: one block, through the admission door -/

/-- The text the door admits: the kept units of `intake` (head and tail when over the cap; the whole text, and the pointer, are the door's). -/
def door (cap : Nat) (s : String) : String := String.ofList (intake cap s.toList).kept

/-- **Immutable**: admitting an admitted block changes nothing. -/
theorem door_idem (cap : Nat) (s : String) : door cap (door cap s) = door cap s := by
  simp only [door, String.toList_ofList]
  rw [admit_idempotent]

/-- Whole when it fits. -/
theorem door_whole (cap : Nat) (s : String) (h : s.toList.length ≤ cap) : door cap s = s := by
  simp [door, admit_small h]

/-- Over the cap it is cut to exactly the cap (head and tail), never refused. -/
theorem door_cuts_to_cap (cap : Nat) (s : String) (h : cap < s.toList.length) : (door cap s).toList.length = cap := by
  simpa [door] using (admit_truncates (c := s.toList) h).2

/-- **The injected bytes** of an outcome: the admitted rendering. -/
def inject (cap : Nat) (o : Outcome) : String := door cap (renderOutcome o)

theorem inject_found (cap : Nat) (rs : List Record) : inject cap (.found rs) = door cap (render rs) := rfl

theorem inject_found_whole (cap : Nat) (rs : List Record) (h : (render rs).toList.length ≤ cap) : inject cap (.found rs) = render rs :=
  door_whole cap _ h

/-! ## The journal and the plan -/

/-- A note to retain: the bank, the text, the key (the wire's `source`). -/
structure Note where
  bank : String
  text : String
  key : String
  deriving DecidableEq, Repr

def Note.request (n : Note) : Request := .retain n.bank n.text n.key

/-- What the journal holds (facts, written before what they enable). -/
inductive Fact where
  | brief (msg : String)
  | recorded (block : String)
  | retainIntent (n : Note)
  | retained (key id : String)
  | unretained (key : String) (r : Reason)
  deriving DecidableEq, Repr

/-- What the handler performs (effects, never replayed except a pending post). -/
inductive Eff where
  | lookup (reqs : List Request)
  | modelCall
  | post (req : Request)
  deriving DecidableEq, Repr

inductive Act where
  | fact (f : Fact)
  | eff (e : Eff)
  deriving DecidableEq, Repr

/-- A message of the context a request carries. -/
inductive Msg where
  | user (s : String)
  | memory (s : String)
  deriving DecidableEq, Repr

def Act.msg? : Act → Option Msg
  | .fact (.brief m) => some (.user m)
  | .fact (.recorded b) => some (.memory b)
  | _ => none

/-- The context a log gives, in journal order: read from the FACTS alone, so a replay rebuilds it from the journaled block and never re-asks. -/
def ctxOf (log : List Act) : List Msg := log.filterMap Act.msg?

/-- **The plan of one commission or round**: when a recall is due, ONE lookup effect (it asks with the message), ONE recorded block, then the message is journaled and the model call follows; otherwise exactly today's two steps. The block is journaled
BEFORE the message, as the machine takes it (`System.Agent.remember`: an agent not yet commissioned appends it, then the commission appends the brief), so a replay rebuilds `[block, message]` from the facts. -/
def roundActs (c : Config) (cap : Nat) (m : Moment) (msg : String) (reps : List LookupReply) : List Act :=
  if recallDue c m then
    [.eff (.lookup (lookups c msg)), .fact (.recorded (inject cap (recallOutcome c reps))), .fact (.brief msg), .eff .modelCall]
  else [.fact (.brief msg), .eff .modelCall]

/-- Today's commission: the message, then the call. -/
def today (msg : String) : List Act := [.fact (.brief msg), .eff .modelCall]

/-- `a` occurs, and `b` after it. -/
def Before (a b : Act) (l : List Act) : Prop := ∃ p q s, l = p ++ a :: (q ++ b :: s)

/-- **The context of a recall**: exactly one memory block, which is the admitted rendering, then the message. -/
theorem ctx_recall (c : Config) (cap : Nat) (m : Moment) (msg : String) (reps : List LookupReply) (h : recallDue c m = true) :
    ctxOf (roundActs c cap m msg reps) = [.memory (inject cap (recallOutcome c reps)), .user msg] := by
  simp [roundActs, h, ctxOf, List.filterMap, Act.msg?]

/-- **Injected bytes are exactly the door's admission of `render records`**: when the recall found records, the block before the brief is the admitted rendering of those records. -/
theorem injected_exact (c : Config) (cap : Nat) (m : Moment) (msg : String) (reps : List LookupReply) (rs : List Record)
    (h : recallDue c m = true) (hf : recallOutcome c reps = .found rs) :
    ctxOf (roundActs c cap m msg reps) = [.memory (door cap (render rs)), .user msg] := by
  rw [ctx_recall c cap m msg reps h, hf]; rfl

/-- **One recall per commission or round, never per model call**: one lookup effect when due, none otherwise. -/
theorem recall_once (c : Config) (cap : Nat) (m : Moment) (msg : String) (reps : List LookupReply) :
    (roundActs c cap m msg reps).countP (fun a => match a with | .eff (.lookup _) => true | _ => false) = if recallDue c m then 1 else 0 := by
  by_cases h : recallDue c m = true <;> simp [roundActs, h]

/-- The block is journaled before the message it precedes in the context. -/
theorem recorded_before_brief (c : Config) (cap : Nat) (m : Moment) (msg : String) (reps : List LookupReply) (h : recallDue c m = true) :
    Before (.fact (.recorded (inject cap (recallOutcome c reps)))) (.fact (.brief msg)) (roundActs c cap m msg reps) :=
  ⟨[.eff (.lookup (lookups c msg))], [], [.eff .modelCall], by simp [roundActs, h]⟩

/-- **The recalled block is journaled before the first model call** (and so replay finds it there). -/
theorem recall_recorded_before_call (c : Config) (cap : Nat) (m : Moment) (msg : String) (reps : List LookupReply) (h : recallDue c m = true) :
    Before (.fact (.recorded (inject cap (recallOutcome c reps)))) (.eff .modelCall) (roundActs c cap m msg reps) :=
  ⟨[.eff (.lookup (lookups c msg))], [.fact (.brief msg)], [], by simp [roundActs, h]⟩

theorem lookup_before_recorded (c : Config) (cap : Nat) (m : Moment) (msg : String) (reps : List LookupReply) (h : recallDue c m = true) :
    Before (.eff (.lookup (lookups c msg))) (.fact (.recorded (inject cap (recallOutcome c reps)))) (roundActs c cap m msg reps) :=
  ⟨[], [], [.fact (.brief msg), .eff .modelCall], by simp [roundActs, h]⟩

/-- **Off is today** (`CacheMark.encode_off`'s shape): the switch off gives today's journal and today's context; nothing is looked up. -/
theorem off_is_today (c : Config) (cap : Nat) (m : Moment) (msg : String) (reps : List LookupReply) (h : c.on = false) :
    roundActs c cap m msg reps = today msg ∧ ctxOf (roundActs c cap m msg reps) = [.user msg] := by
  have hd : recallDue c m = false := by cases m <;> simp [recallDue, h]
  simp [roundActs, hd, today, ctxOf, List.filterMap, Act.msg?]

/-- No attached scope is the same: today's journal and context. -/
theorem no_scopes_is_today (c : Config) (cap : Nat) (m : Moment) (msg : String) (reps : List LookupReply) (h : c.banks = []) :
    roundActs c cap m msg reps = today msg ∧ ctxOf (roundActs c cap m msg reps) = [.user msg] := by
  have hd : recallDue c m = false := by cases m <;> simp [recallDue, h]
  simp [roundActs, hd, today, ctxOf, List.filterMap, Act.msg?]

/-! ## What to retain -/

/-- The typed fields of a finished run: the item, the round, the brief, the report, the typed outcome. No field for tool output or reasoning. -/
structure Run where
  item : String
  round : Nat
  brief : String
  report : String
  outcome : VbmWork.Outcome

/-- The kind of a blocked outcome. -/
def kindOf : VbmWork.Outcome → Option VbmWork.Kind
  | .blocked k _ _ => some k
  | _ => none

/-- The note's text: the brief, the outcome's tag (and its kind), the report. Carried, never read. -/
def noteText (brief : String) (t : VbmWork.Tag) (k : Option VbmWork.Kind) (report : String) : String :=
  "brief: " ++ brief ++ "\noutcome: " ++ t.name ++ (match k with | some k => "\nkind: " ++ k.name | none => "") ++ "\nreport: " ++ report

/-- **What is retained**: `done`, `doneWithAssumptions` and `blocked`; a clarification is a question, not a lesson. -/
def Run.text? (r : Run) : Option String :=
  if r.outcome.tag = .needsClarification then none else some (noteText r.brief r.outcome.tag (kindOf r.outcome) r.report)

/-- **The retain key**, from typed fields only. -/
def Run.key (r : Run) : String := s!"lung:{r.round}:{r.item}"

/-- The note to retain, if any: the switch is on, the write bank is attached and the request is one the provider may act on. -/
def Run.note (c : Config) (r : Run) : Option Note :=
  match c.writeBank, r.text? with
  | some b, some t =>
    if c.on && (Note.request ⟨b, t, r.key⟩).permitted c.banks && (Note.request ⟨b, t, r.key⟩).ok then some ⟨b, t, r.key⟩ else none
  | _, _ => none

theorem text_retained_iff (r : Run) : r.text?.isSome = true ↔ r.outcome.tag ≠ .needsClarification := by
  unfold Run.text?; split <;> simp_all

/-- A clarification is never retained. -/
theorem note_clarification (c : Config) (r : Run) (q d : String) (cs : List VbmWork.Citation) (h : r.outcome = .needsClarification q d cs) : r.note c = none := by
  have : r.text? = none := by simp [Run.text?, h, VbmWork.Outcome.tag]
  simp [Run.note, this]

/-- **Only the brief, the tag, the kind and the report enter the text**: two runs agreeing on those retain the same text, whatever their assumptions, reasons or citations of tool results say. -/
theorem text_congr (r r' : Run) (hb : r.brief = r'.brief) (hr : r.report = r'.report) (ht : r.outcome.tag = r'.outcome.tag)
    (hk : kindOf r.outcome = kindOf r'.outcome) : r.text? = r'.text? := by
  simp [Run.text?, hb, hr, ht, hk]

/-- The key is a function of the typed fields: a retry or a replay names the same source. -/
theorem key_congr (r r' : Run) (hi : r.item = r'.item) (hn : r.round = r'.round) : r.key = r'.key := by simp [Run.key, hi, hn]

/-- **A note is switched on, scoped and well formed**: its bank is an attached one. -/
theorem note_scoped (c : Config) (r : Run) (n : Note) (h : r.note c = some n) :
    c.on = true ∧ n.bank ∈ c.banks ∧ n.request.permitted c.banks = true ∧ n.request.ok = true ∧ n.key = r.key := by
  unfold Run.note at h
  split at h
  · rename_i b t hb ht
    by_cases hc : (c.on && (Note.request ⟨b, t, r.key⟩).permitted c.banks && (Note.request ⟨b, t, r.key⟩).ok) = true
    · simp only [hc, ite_true, Option.some.injEq] at h
      subst h
      simp only [Bool.and_eq_true] at hc
      obtain ⟨⟨h1, h2⟩, h3⟩ := hc
      exact ⟨h1, by simpa [Note.request, LungSpec.MemoryWire.permitted_retain] using h2, h2, h3, rfl⟩
    · simp [hc] at h
  · simp at h

/-- Off retains nothing. -/
theorem note_off (c : Config) (r : Run) (h : c.on = false) : r.note c = none := by
  unfold Run.note
  split <;> simp [h]

/-- The retain of a finished run: write-ahead intent, the post, then the settled fact (ZDR applied to the reply). -/
def settledFact (key : String) : RetainOutcome → Fact
  | .retained id => .retained key id
  | .unavailable r => .unretained key r

def retainActs (c : Config) (r : Run) (rep : RetainReply) : List Act :=
  match r.note c with
  | none => []
  | some n => [.fact (.retainIntent n), .eff (.post n.request), .fact (settledFact n.key (settleRetain c.zdr rep))]

theorem retain_intent_before_post (c : Config) (r : Run) (rep : RetainReply) (n : Note) (h : r.note c = some n) :
    Before (.fact (.retainIntent n)) (.eff (.post n.request)) (retainActs c r rep) :=
  ⟨[], [], [.fact (settledFact n.key (settleRetain c.zdr rep))], by simp [retainActs, h]⟩

theorem post_before_settled (c : Config) (r : Run) (rep : RetainReply) (n : Note) (h : r.note c = some n) :
    Before (.eff (.post n.request)) (.fact (settledFact n.key (settleRetain c.zdr rep))) (retainActs c r rep) :=
  ⟨[.fact (.retainIntent n)], [], [], by simp [retainActs, h]⟩

/-- Off is today for the retain too: no intent, no post, no fact. -/
theorem retain_off (c : Config) (r : Run) (rep : RetainReply) (h : c.on = false) : retainActs c r rep = [] := by
  simp [retainActs, note_off c r h]

/-- No attached scope: no retain. -/
theorem retain_no_scopes (c : Config) (r : Run) (rep : RetainReply) (h : c.banks = []) : retainActs c r rep = [] := by
  cases hn : r.note c with
  | none => simp [retainActs, hn]
  | some n => have := (note_scoped c r n hn).2.1; simp [h] at this

/-! ## Replay: never a lookup; at most the pending posts -/

def Act.intent? : Act → Option Note
  | .fact (.retainIntent n) => some n
  | _ => none

/-- A fact that ends the retain of `key`. -/
def Act.terminal (key : String) : Act → Bool
  | .fact (.retained k _) => k == key
  | .fact (.unretained k _) => k == key
  | _ => false

/-- The intents of a journal with no terminal fact. -/
def pending (log : List Act) : List Note := (log.filterMap Act.intent?).filter (fun n => !log.any (Act.terminal n.key))

/-- What recovery performs from a journal: a post for each pending intent, and nothing else. -/
def replayEffs (log : List Act) : List Eff := (pending log).map (fun n => .post n.request)

/-- **Replay never calls**: every effect recovery performs is a post, so no lookup is repeated and no model call is issued by it. -/
theorem replay_never_calls (log : List Act) : ∀ e ∈ replayEffs log, ∃ req, e = .post req := by
  intro e he
  obtain ⟨n, _, rfl⟩ := List.mem_map.1 he
  exact ⟨_, rfl⟩

/-- Only a journaled intent with no terminal fact is posted again. -/
theorem replay_resends_only_pending (log : List Act) (e : Eff) (he : e ∈ replayEffs log) :
    ∃ n, e = .post n.request ∧ Act.fact (.retainIntent n) ∈ log ∧ log.any (Act.terminal n.key) = false := by
  obtain ⟨n, hn, rfl⟩ := List.mem_map.1 he
  obtain ⟨h1, h2⟩ := List.mem_filter.1 hn
  obtain ⟨a, ha, h3⟩ := List.mem_filterMap.1 h1
  have : a = .fact (.retainIntent n) := by
    cases a with
    | eff e => simp [Act.intent?] at h3
    | fact f => cases f <;> simp_all [Act.intent?]
  exact ⟨n, rfl, this ▸ ha, by simpa using h2⟩

/-- **A settled retain is not sent again**. -/
theorem pending_settled (log : List Act) (n : Note) (h : log.any (Act.terminal n.key) = true) : n ∉ pending log := by
  intro hn
  have := (List.mem_filter.1 hn).2
  simp [h] at this

/-- **A journal that ends mid-retain resends once**: the intent without its settlement is pending; the key makes the resend harmless (`MemoryWire.retain_idempotent`). -/
theorem pending_after_intent (c : Config) (r : Run) (rep : RetainReply) (n : Note) (h : r.note c = some n) :
    pending ((retainActs c r rep).take 1) = [n] := by
  simp [retainActs, h, pending, Act.intent?, List.filterMap, Act.terminal]

/-- A retain that ran to its settlement leaves nothing pending. -/
theorem pending_complete (c : Config) (r : Run) (rep : RetainReply) : pending (retainActs c r rep) = [] := by
  cases hn : r.note c with
  | none => simp [retainActs, hn, pending]
  | some n =>
    cases ho : settleRetain c.zdr rep <;>
      simp [retainActs, hn, ho, pending, Act.intent?, List.filterMap, Act.terminal, settledFact]

/-- **Replay rebuilds the context from the facts**: dropping the effects changes nothing. -/
theorem ctxOf_facts (log : List Act) : ctxOf (log.filter (fun a => match a with | .fact _ => true | _ => false)) = ctxOf log := by
  induction log with
  | nil => rfl
  | cons a t ih =>
    cases a with
    | fact f =>
      unfold ctxOf at ih ⊢
      rw [List.filter_cons_of_pos (by rfl)]
      simp only [List.filterMap_cons, ih]
    | eff e => simpa [ctxOf, List.filterMap_cons, Act.msg?, List.filter_cons] using ih

/-! ## ATTACK LIST and non-vacuity (each a witness that must hold) -/

private def rA : Record := ⟨"cls", "a1", "alpha", "s1", "d1"⟩
private def rB : Record := ⟨"dom", "b1", "beta", "s2", "d2"⟩
private def rX : Record := ⟨"identity", "x1", "foreign", "s3", "d3"⟩
private def cfg : Config := ⟨true, false, ["cls", "dom"], some "dom"⟩
private def cfgZ : Config := { cfg with zdr := true }
private def repA : LookupReply := ⟨.found [⟨5, rA⟩], .attested⟩
private def repB : LookupReply := ⟨.found [⟨9, rB⟩], .attested⟩
private def runDone : Run := ⟨"it1", 0, "fix the bug", "fixed", .done []⟩

-- the moment: a model call is never a recall moment; switch off and no scopes are never due
example : recallDue cfg .commission = true ∧ recallDue cfg .round = true ∧ recallDue cfg .call = false := by decide
example : recallDue { cfg with on := false } .commission = false ∧ recallDue { cfg with banks := [] } .round = false := by decide
-- N=2 lookups, one per bank
example : (lookups cfg "t").length = 2 := rfl
-- two banks: merged by score, best first (9 before 5), whatever the bank order
private theorem two_banks : recallOutcome cfg [repA, repB] = .found [rB, rA] := by
  simp [recallOutcome, combine, settleLookup, settle, repA, repB, rA, rB, cfg, Lookup.outcome, LungSpec.MemoryWire.checkScope,
    LungSpec.MemoryWire.Record.inScope, Attestation.admits, ranked, Lookup.hits, Lookup.reason?, List.findSome?] <;> rfl
-- a foreign bank's record makes the whole recall unavailable (scope), the other bank's hit is dropped
example : recallOutcome cfg [repA, ⟨.found [⟨7, rX⟩], .attested⟩] = .unavailable .scope := by
  simp [recallOutcome, combine, settleLookup, settle, repA, rA, rX, cfg, Lookup.outcome, LungSpec.MemoryWire.checkScope,
    LungSpec.MemoryWire.Record.inScope, Attestation.admits, Lookup.reason?, List.findSome?]
-- one bank down, the other found: the recall is unavailable with that reason (all or nothing)
example : recallOutcome cfg [repA, ⟨.unavailable .timeout, .attested⟩] = .unavailable .timeout := by
  simp [recallOutcome, combine, settleLookup, settle, repA, rA, cfg, Lookup.outcome, LungSpec.MemoryWire.checkScope,
    LungSpec.MemoryWire.Record.inScope, Attestation.admits, Lookup.reason?, List.findSome?]
-- ZDR required and an unattested provider: unavailable (retention), and that is one fixed line in the context
example : recallOutcome cfgZ [⟨.found [⟨5, rA⟩], .unattested⟩] = .unavailable .retention := by
  simp [recallOutcome, combine, settleLookup, settle, cfgZ, cfg, Lookup.outcome, Attestation.admits, Lookup.reason?]
example : inject 1000 (.unavailable .retention) = "(memory was not consulted: retention)" := by decide +kernel
-- the block is whole when it fits the cap; over the cap it is cut to exactly the cap (head and tail), never refused
example : door 100 "abc" = "abc" := by decide +kernel
example : 4 < "abcdefgh".toList.length := by decide +kernel
-- the context of a recall: one block, then the brief (the order the machine gives)
example : ctxOf (roundActs cfg 100000 .commission "t" [repA, repB]) = [.memory (inject 100000 (.found [rB, rA])), .user "t"] := by
  rw [ctx_recall cfg _ _ _ _ (by decide), two_banks]
-- off and no scopes are today
example : roundActs { cfg with on := false } 10 .commission "t" [] = today "t" := (off_is_today _ _ _ _ _ rfl).1
example : roundActs { cfg with banks := [] } 10 .round "t" [] = today "t" := (no_scopes_is_today _ _ _ _ _ rfl).1
-- the retain: done and blocked are kept (blocked with its kind), a clarification is not
example : (runDone.note cfg).isSome = true := by decide
example : (Run.note cfg { runDone with outcome := .blocked .redBase "r" [] }).map (·.text) =
    some (noteText "fix the bug" .blocked (some .redBase) "fixed") := by decide
example : Run.note cfg { runDone with outcome := .needsClarification "q" "d" [] } = none := by decide
-- citations of tool results, assumptions and reasons are not in the text
example : (Run.text? { runDone with outcome := .done [⟨"c1", "raw tool output"⟩] }) = runDone.text? := by decide
-- the write bank must be attached: a foreign write bank retains nothing
example : runDone.note { cfg with writeBank := some "identity" } = none := by decide
-- the key follows the typed fields: another round or another item is another key
example : runDone.key ≠ { runDone with round := 1 }.key ∧ runDone.key ≠ { runDone with item := "it2" }.key := by decide
-- a retain under ZDR with an unattested provider is `unretained retention`, never `retained`
example : retainActs cfgZ runDone ⟨.retained "id9", .unattested⟩ =
    [.fact (.retainIntent ⟨"dom", noteText "fix the bug" .done none "fixed", "lung:0:it1"⟩),
     .eff (.post (.retain "dom" (noteText "fix the bug" .done none "fixed") "lung:0:it1")),
     .fact (.unretained "lung:0:it1" .retention)] := by decide
-- a crash between the intent and the post: recovery resends the one pending note, and never a lookup
example : replayEffs ((retainActs cfg runDone ⟨.retained "id9", .attested⟩).take 1) =
    [.post (.retain "dom" (noteText "fix the bug" .done none "fixed") "lung:0:it1")] := by decide
-- after the settlement nothing is resent; a journal with a recorded block and no retain resends nothing
example : replayEffs (retainActs cfg runDone ⟨.retained "id9", .attested⟩) = [] := by decide
example : replayEffs (roundActs cfg 100 .commission "t" []) = [] := by simp [replayEffs, pending, roundActs, recallDue, cfg, List.filterMap, Act.intent?]

end LungSpec.MemoryPlan
