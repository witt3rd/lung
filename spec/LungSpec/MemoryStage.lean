import LeanJson.Compat
import LungSpec.MemoryBanks
import LungSpec.MemoryNote
import LungSpec.MemoryRoute
import LungSpec.MemoryReflect
import LungSpec.MemoryRun
import LungSpec.MemoryPlan
import LungSpec.MemoryWire
import LungSpec.Policy
import LungSpec.JsonRead
import LungSpec.Codec

/-! # LungSpec.MemoryStage: disjoint staging banks and write-ahead staging order law (slice 16, decision 0076)

incubating: candidate vbm-memory-judge

Pure, unwired specification for `I-12` (slice 16, decision `0076`):
- **Staging bank naming & disjointness** (`stageBank`, `StageRule`, `stageBank_wellFormed`,
  `stageBank_injective`, `stage_disjoint`, `staged_never_recalled`):
  an accepted note is written to `<stage_prefix><target bank name>`, where `stage_prefix` is
  profile DATA required to be well-formed and unrelated (`MemoryBanks.related = false`) to the
  class prefix, domain prefix, and any identity bank. Consequently, no staging bank ever equals
  an attached bank (`class`, `domain`, or `identity`), and `MemoryPlan.lookups` /
  `MemoryPlan.recallOutcome` over attached banks never queries or returns a staging bank
  (`staged_never_recalled`).
- **Write-ahead staging program & order law** (`stageKey`, `StageConfig`, `stageNote?`,
  `StageFact`, `StageAct`, `stageActs`, `stagePending`, `stageReplayEffs`):
  - `acts_post_iff_write`: `stageActs` emits a `.post` effect iff the note's `MemoryRoute.Verdict`
    is `.write t` (under an enabled `StageConfig` with a valid target bank); a `.drop` verdict
    never posts (`acts_drop_empty`).
  - `stage_intent_before_post`, `stage_post_before_terminal`: write-ahead intent (`memory.stage`)
    is journaled before the `.post`, and the `.post` precedes the single terminal record
    (`memory.staged` or `memory.unstaged`).
  - `stage_replay_resends_only_pending`: recovery resends only `memory.stage` intents with no
    terminal record (`stage_pending_settled`, `stage_pending_after_intent`, `stage_pending_complete`).
  - `stage_off`: switch off (`on = false`) or absent `stagePrefix` produces no acts (`[]`).

Pure: no I/O, no heuristic, no numeric cap.
-/

open LeanJson.Compat

namespace LungSpec.MemoryStage

open LungSpec.MemoryBanks (wellFormed related classBank domainBank attach)
open LungSpec.MemoryNote (Note Target)
abbrev RouteVerdict := LungSpec.MemoryRoute.Verdict
open LungSpec.MemoryPlan (Config LookupReply lookups recallOutcome)
open LungSpec.MemoryWire (Reason Request RetainOutcome RetainReply settleRetain)
open LungSpec.Records (mkObj_get)

/-! ## Staging bank naming and disjointness -/

/-- Staging bank name for a target bank: `<stage_prefix><target_bank>`. -/
def stageBank (stagePrefix targetBank : String) : String :=
  stagePrefix ++ targetBank

theorem stageBank_wellFormed {p t : String} (hp : wellFormed p = true) (ht : wellFormed t = true) :
    wellFormed (stageBank p t) = true :=
  MemoryBanks.wellFormed_append hp ht

private theorem str_append_left_cancel {a b c : String} (h : a ++ b = a ++ c) : b = c := by
  have := congrArg String.toList h
  simp only [String.toList_append] at this
  exact String.toList_injective (List.append_cancel_left this)

/-- Two targets under the same `stagePrefix` never share a staging bank. -/
theorem stageBank_injective (p t₁ t₂ : String) (h : stageBank p t₁ = stageBank p t₂) : t₁ = t₂ :=
  str_append_left_cancel h

private theorem prefix_or {p q a b : List Char} (h : p ++ a = q ++ b) :
    p.isPrefixOf q = true ∨ q.isPrefixOf p = true := by
  have h1 : p <+: q ++ b := ⟨a, h⟩
  have h2 : q <+: q ++ b := List.prefix_append q b
  rcases Nat.le_total p.length q.length with hl | hl
  · exact Or.inl (List.isPrefixOf_iff_prefix.2 (List.prefix_of_prefix_length_le h1 h2 hl))
  · exact Or.inr (List.isPrefixOf_iff_prefix.2 (List.prefix_of_prefix_length_le h2 h1 hl))

private theorem append_ne_of_unrelated {p₁ p₂ t₁ t₂ : String} (h : related p₁ p₂ = false) :
    p₁ ++ t₁ ≠ p₂ ++ t₂ := by
  intro he
  have he' := congrArg String.toList he
  simp only [String.toList_append] at he'
  unfold related at h
  rcases prefix_or he' with h1 | h1 <;> simp [h1] at h

private theorem append_ne_exact_of_unrelated {p t i : String} (h : related p i = false) :
    p ++ t ≠ i := by
  have h' : p ++ t ≠ i ++ "" := append_ne_of_unrelated h
  simpa using h'

/-- A `MemoryBanks.Rule` extended with a `stagePrefix` for staging banks. -/
structure StageRule where
  rule : MemoryBanks.Rule
  stagePrefix : String
  deriving DecidableEq, Repr

/-- **Usable staging rule**: the underlying `MemoryBanks.Rule` is usable, `stagePrefix` is
    well-formed, and `stagePrefix` is unrelated to `classPrefix`, `domainPrefix`, and any
    `identity` bank. -/
def StageRule.ok (sr : StageRule) : Bool :=
  sr.rule.ok &&
  wellFormed sr.stagePrefix &&
  !related sr.stagePrefix sr.rule.classPrefix &&
  !related sr.stagePrefix sr.rule.domainPrefix &&
  (match sr.rule.identity with | none => true | some i => !related sr.stagePrefix i)

theorem StageRule.ok_parts (sr : StageRule) (h : sr.ok = true) :
    sr.rule.ok = true ∧
    wellFormed sr.stagePrefix = true ∧
    related sr.stagePrefix sr.rule.classPrefix = false ∧
    related sr.stagePrefix sr.rule.domainPrefix = false ∧
    (∀ i, sr.rule.identity = some i → related sr.stagePrefix i = false) := by
  unfold StageRule.ok at h
  simp only [Bool.and_eq_true, Bool.not_eq_true'] at h
  obtain ⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩ := h
  refine ⟨h1, h2, h3, h4, fun i hi => ?_⟩
  rw [hi] at h5
  simpa using h5

/-- **Staging banks are disjoint from all attached banks**: for any usable `StageRule`, any
    project, and any target bank name, `stageBank sr.stagePrefix target` is never in the
    run's attached recall `banks`. -/
theorem stage_disjoint (sr : StageRule) (hok : sr.ok = true) (project target : String)
    (a : MemoryBanks.Attached) (ha : attach sr.rule project = some a) :
    stageBank sr.stagePrefix target ∉ a.banks := by
  obtain ⟨_, _, hcls, hdom, hid⟩ := sr.ok_parts hok
  obtain ⟨_, _, _, hs⟩ := MemoryBanks.attach_shape sr.rule project a ha
  have hc : stageBank sr.stagePrefix target ≠ classBank sr.rule :=
    append_ne_of_unrelated hcls
  have hd : stageBank sr.stagePrefix target ≠ domainBank sr.rule project :=
    append_ne_of_unrelated hdom
  rcases hs with ⟨_, hb⟩ | ⟨i, hi, _, _, hb⟩
  · rw [hb]
    simp [hc, hd]
  · rw [hb]
    have hii : stageBank sr.stagePrefix target ≠ i :=
      append_ne_exact_of_unrelated (hid i hi)
    simp [hc, hd, hii]

/-- **Staged notes are never recalled**: every lookup request built by `MemoryPlan.lookups`
    over a run's attached banks names only attached banks, never a staging bank. -/
theorem staged_never_recalled_lookups (sr : StageRule) (hok : sr.ok = true) (project target : String)
    (a : MemoryBanks.Attached) (ha : attach sr.rule project = some a)
    (c : Config) (hcb : c.banks = a.banks) (msg : String) :
    ∀ q ∈ lookups c msg, q ≠ Request.recallTask msg [stageBank sr.stagePrefix target] := by
  intro q hq heq
  have hsc := (MemoryPlan.lookups_scoped c msg q hq).1
  obtain ⟨b, hb, rfl⟩ := hsc
  simp only [Request.recallTask.injEq, List.cons.injEq, and_true] at heq
  obtain ⟨_, hbeq⟩ := heq
  rw [hcb] at hb
  exact stage_disjoint sr hok project target a ha (hbeq ▸ hb)

/-- **Staged notes are never returned by recall**: when `MemoryPlan.recallOutcome` over
    attached banks returns `.found rs`, no record in `rs` comes from a staging bank. -/
theorem staged_never_recalled (sr : StageRule) (hok : sr.ok = true) (project target : String)
    (a : MemoryBanks.Attached) (ha : attach sr.rule project = some a)
    (c : Config) (hcb : c.banks = a.banks) (reps : List LookupReply)
    (rs : List MemoryWire.Record) (hf : recallOutcome c reps = .found rs) :
    ∀ r ∈ rs, r.bank ≠ stageBank sr.stagePrefix target := by
  intro r hr hbank
  have hin := MemoryPlan.combine_scope_safe c reps rs hf r hr
  rw [hcb, hbank] at hin
  exact stage_disjoint sr hok project target a ha hin

/-! ## Staging keys, config, and note construction -/

/-- Idempotent staging key for the `idx`-th reflected note of `runId`: `lung:<runId>:ref:<idx>`. -/
def stageKey (runId : String) (idx : Nat) : String :=
  s!"lung:{runId}:ref:{idx}"

theorem stageKey_congr (r₁ r₂ : String) (i₁ i₂ : Nat) (hr : r₁ = r₂) (hi : i₁ = i₂) :
    stageKey r₁ i₁ = stageKey r₂ i₂ := by
  simp [stageKey, hr, hi]

/-- Staging configuration: switch, ZDR requirement, optional stage prefix (absent = off),
    and the write-only set of staging banks. -/
structure StageConfig where
  on : Bool
  zdr : Bool
  stagePrefix : Option String
  stageBanks : List String
  deriving DecidableEq, Repr

/-- Build the `MemoryPlan.Note` to stage for a judged `Verdict`, if staging is enabled and
    the verdict is `.write t`. Drops (`RouteVerdict.drop _`), switch-off (`on = false`), and
    absent `stagePrefix` all yield `none`. -/
def stageNote? (cfg : StageConfig) (runId : String) (idx : Nat) (n : Note)
    (v : RouteVerdict) (targetBankOf : Target → Option String) : Option MemoryPlan.Note :=
  match cfg.on, cfg.stagePrefix, v with
  | true, some pfx, .write t =>
    match targetBankOf t with
    | none => none
    | some tb =>
      let sb := stageBank pfx tb
      let key := stageKey runId idx
      let text := Policy.redactText n.render
      let sn : MemoryPlan.Note := ⟨sb, text, key⟩
      if cfg.stageBanks.contains sb && sn.request.ok then some sn else none
  | _, _, _ => none

theorem stageNote_off (cfg : StageConfig) (runId : String) (idx : Nat) (n : Note)
    (v : RouteVerdict) (targetBankOf : Target → Option String) (h : cfg.on = false) :
    stageNote? cfg runId idx n v targetBankOf = none := by
  simp [stageNote?, h]

theorem stageNote_no_prefix (cfg : StageConfig) (runId : String) (idx : Nat) (n : Note)
    (v : RouteVerdict) (targetBankOf : Target → Option String) (h : cfg.stagePrefix = none) :
    stageNote? cfg runId idx n v targetBankOf = none := by
  unfold stageNote?
  cases cfg.on <;> simp [h]

theorem stageNote_drop (cfg : StageConfig) (runId : String) (idx : Nat) (n : Note)
    (reason : MemoryRoute.DropReason) (targetBankOf : Target → Option String) :
    stageNote? cfg runId idx n (.drop reason) targetBankOf = none := by
  unfold stageNote?
  cases cfg.on <;> cases cfg.stagePrefix <;> simp

theorem stageNote_some_implies_write (cfg : StageConfig) (runId : String) (idx : Nat) (n : Note)
    (v : RouteVerdict) (targetBankOf : Target → Option String) (sn : MemoryPlan.Note)
    (h : stageNote? cfg runId idx n v targetBankOf = some sn) :
    cfg.on = true ∧ (∃ pfx, cfg.stagePrefix = some pfx) ∧ ∃ t, v = .write t := by
  unfold stageNote? at h
  cases hon : cfg.on <;> simp [hon] at h
  cases hp : cfg.stagePrefix <;> simp [hp] at h
  cases hv : v <;> simp [hv] at h
  exact ⟨rfl, ⟨_, rfl⟩, ⟨_, rfl⟩⟩

/-! ## Journal facts, write-ahead staging program, and order law -/

def stageIntentKind : String := "memory.stage"
def stagedKind : String := "memory.staged"
def unstagedKind : String := "memory.unstaged"

def stageIntentJson (n : MemoryPlan.Note) (h : Nat) : Json :=
  Json.mkObj [("key", n.key), ("scope", n.bank), ("text", h)]

def stageIntentRec (n : MemoryPlan.Note) (h : Nat) : Entry :=
  .record stageIntentKind (stageIntentJson n h).compress

def stageSettledRec (key : String) : RetainOutcome → Entry
  | .retained id => .record stagedKind (Json.mkObj [("key", key), ("id", id)]).compress
  | .unavailable r => .record unstagedKind (Json.mkObj (("key", Json.str key) :: r.fields.map fun p => (p.1, p.2))).compress

/-- Journal facts for staging a note. -/
inductive StageFact where
  | stageIntent (n : MemoryPlan.Note)
  | staged (key id : String)
  | unstaged (key : String) (r : Reason)
  deriving DecidableEq, Repr

/-- Effects for staging a note. -/
inductive StageEff where
  | post (req : Request)
  deriving DecidableEq, Repr

/-- Actions of the staging program. -/
inductive StageAct where
  | fact (f : StageFact)
  | eff (e : StageEff)
  deriving DecidableEq, Repr

def StageBefore (a b : StageAct) (l : List StageAct) : Prop :=
  ∃ p q s, l = p ++ a :: (q ++ b :: s)

def stageSettledFact (key : String) : RetainOutcome → StageFact
  | .retained id => .staged key id
  | .unavailable r => .unstaged key r

/-- **The staging write program**: when `stageNote?` yields `some sn`, write-ahead intent
    (`memory.stage`), then `.post sn.request`, then the single terminal fact
    (`memory.staged` or `memory.unstaged` with ZDR applied). Otherwise `[]`. -/
def stageActs (cfg : StageConfig) (runId : String) (idx : Nat) (n : Note)
    (v : RouteVerdict) (targetBankOf : Target → Option String) (rep : RetainReply) : List StageAct :=
  match stageNote? cfg runId idx n v targetBankOf with
  | none => []
  | some sn =>
    [ .fact (.stageIntent sn)
    , .eff (.post sn.request)
    , .fact (stageSettledFact sn.key (settleRetain cfg.zdr rep)) ]

private def isPostAct : StageAct → Bool
  | .eff (.post _) => true
  | _ => false

/-- **Off is today**: with `on = false` or `stagePrefix = none`, `stageActs` is empty. -/
theorem stage_off_of_disabled (cfg : StageConfig) (runId : String) (idx : Nat) (n : Note)
    (v : RouteVerdict) (targetBankOf : Target → Option String) (rep : RetainReply)
    (h : cfg.on = false) :
    stageActs cfg runId idx n v targetBankOf rep = [] := by
  simp [stageActs, stageNote_off cfg runId idx n v targetBankOf h]

theorem stage_off_of_no_prefix (cfg : StageConfig) (runId : String) (idx : Nat) (n : Note)
    (v : RouteVerdict) (targetBankOf : Target → Option String) (rep : RetainReply)
    (h : cfg.stagePrefix = none) :
    stageActs cfg runId idx n v targetBankOf rep = [] := by
  simp [stageActs, stageNote_no_prefix cfg runId idx n v targetBankOf h]

/-- **A dropped note is never staged**. -/
theorem acts_drop_empty (cfg : StageConfig) (runId : String) (idx : Nat) (n : Note)
    (reason : MemoryRoute.DropReason) (targetBankOf : Target → Option String) (rep : RetainReply) :
    stageActs cfg runId idx n (.drop reason) targetBankOf rep = [] := by
  simp [stageActs, stageNote_drop]

/-- **`stageActs` holds a post iff `stageNote?` succeeds (and hence `v` is a `.write`)**:
    when `cfg.on = true`, `cfg.stagePrefix = some pfx`, `targetBankOf` resolves to a bank in
    `cfg.stageBanks`, and `runId` or `pfx`/`tb` is non-empty (so `sn.request.ok = true`),
    `stageActs` contains a `.post` iff `v` is `.write`. -/
theorem acts_post_iff_write (cfg : StageConfig) (runId : String) (idx : Nat) (n : Note)
    (v : RouteVerdict) (targetBankOf : Target → Option String) (rep : RetainReply)
    (hon : cfg.on = true) (pfx : String) (hpfx : cfg.stagePrefix = some pfx)
    (htb : ∀ t, ∃ tb, targetBankOf t = some tb ∧ cfg.stageBanks.contains (stageBank pfx tb) = true ∧ (stageBank pfx tb != "") = true) :
    (∃ req, StageAct.eff (.post req) ∈ stageActs cfg runId idx n v targetBankOf rep) ↔ ∃ t, v = .write t := by
  constructor
  · rintro ⟨req, hmem⟩
    unfold stageActs at hmem
    cases hsn : stageNote? cfg runId idx n v targetBankOf with
    | none => simp [hsn] at hmem
    | some sn => exact (stageNote_some_implies_write cfg runId idx n v targetBankOf sn hsn).2.2
  · rintro ⟨t, rfl⟩
    obtain ⟨tb, htb1, htb2, htb3⟩ := htb t
    have hkey : (stageKey runId idx != "") = true := by
      simp [stageKey]
    have hmem : stageBank pfx tb ∈ cfg.stageBanks := List.contains_iff_mem.mp htb2
    have hsn : stageNote? cfg runId idx n (.write t) targetBankOf =
        some ⟨stageBank pfx tb, Policy.redactText n.render, stageKey runId idx⟩ := by
      simp [stageNote?, hon, hpfx, htb1, hmem, MemoryPlan.Note.request, MemoryWire.Request.ok, htb3, hkey]
    refine ⟨(MemoryPlan.Note.mk (stageBank pfx tb) (Policy.redactText n.render) (stageKey runId idx)).request, ?_⟩
    simp [stageActs, hsn]

/-- **Order law (1/2)**: the write-ahead intent (`memory.stage`) precedes the `.post` effect. -/
theorem stage_intent_before_post (cfg : StageConfig) (runId : String) (idx : Nat) (n : Note)
    (v : RouteVerdict) (targetBankOf : Target → Option String) (rep : RetainReply)
    (sn : MemoryPlan.Note) (h : stageNote? cfg runId idx n v targetBankOf = some sn) :
    StageBefore (.fact (.stageIntent sn)) (.eff (.post sn.request))
      (stageActs cfg runId idx n v targetBankOf rep) :=
  ⟨[], [], [.fact (stageSettledFact sn.key (settleRetain cfg.zdr rep))], by simp [stageActs, h]⟩

/-- **Order law (2/2)**: the `.post` effect precedes the single terminal fact. -/
theorem stage_post_before_terminal (cfg : StageConfig) (runId : String) (idx : Nat) (n : Note)
    (v : RouteVerdict) (targetBankOf : Target → Option String) (rep : RetainReply)
    (sn : MemoryPlan.Note) (h : stageNote? cfg runId idx n v targetBankOf = some sn) :
    StageBefore (.eff (.post sn.request)) (.fact (stageSettledFact sn.key (settleRetain cfg.zdr rep)))
      (stageActs cfg runId idx n v targetBankOf rep) :=
  ⟨[.fact (.stageIntent sn)], [], [], by simp [stageActs, h]⟩

/-! ## Recovery / Replay: only pending intents are resent -/

def StageAct.intent? : StageAct → Option MemoryPlan.Note
  | .fact (.stageIntent n) => some n
  | _ => none

def StageAct.terminal (key : String) : StageAct → Bool
  | .fact (.staged k _) => k == key
  | .fact (.unstaged k _) => k == key
  | _ => false

/-- Staging intents with no terminal record (`memory.staged` or `memory.unstaged`). -/
def stagePending (log : List StageAct) : List MemoryPlan.Note :=
  (log.filterMap StageAct.intent?).filter (fun n => !log.any (StageAct.terminal n.key))

/-- Effects recovery performs: a `.post` for each pending staging intent, and nothing else. -/
def stageReplayEffs (log : List StageAct) : List StageEff :=
  (stagePending log).map (fun n => .post n.request)

/-- **Replay only resends pending staging intents**. -/
theorem stage_replay_resends_only_pending (log : List StageAct) (e : StageEff)
    (he : e ∈ stageReplayEffs log) :
    ∃ n, e = .post n.request ∧
      StageAct.fact (.stageIntent n) ∈ log ∧
      log.any (StageAct.terminal n.key) = false := by
  obtain ⟨n, hn, rfl⟩ := List.mem_map.1 he
  obtain ⟨h1, h2⟩ := List.mem_filter.1 hn
  obtain ⟨a, ha, h3⟩ := List.mem_filterMap.1 h1
  have : a = .fact (.stageIntent n) := by
    cases a with
    | eff e => simp [StageAct.intent?] at h3
    | fact f => cases f <;> simp_all [StageAct.intent?]
  exact ⟨n, rfl, this ▸ ha, by simpa using h2⟩

/-- **A settled staging key is never pending**. -/
theorem stage_pending_settled (log : List StageAct) (n : MemoryPlan.Note)
    (h : log.any (StageAct.terminal n.key) = true) : n ∉ stagePending log := by
  intro hn
  have := (List.mem_filter.1 hn).2
  simp [h] at this

/-- **A crash right after the write-ahead intent leaves the one note pending**. -/
theorem stage_pending_after_intent (cfg : StageConfig) (runId : String) (idx : Nat) (n : Note)
    (v : RouteVerdict) (targetBankOf : Target → Option String) (rep : RetainReply)
    (sn : MemoryPlan.Note) (h : stageNote? cfg runId idx n v targetBankOf = some sn) :
    stagePending ((stageActs cfg runId idx n v targetBankOf rep).take 1) = [sn] := by
  simp [stageActs, h, stagePending, StageAct.intent?, List.filterMap, StageAct.terminal]

/-- **A completed staging write leaves nothing pending**. -/
theorem stage_pending_complete (cfg : StageConfig) (runId : String) (idx : Nat) (n : Note)
    (v : RouteVerdict) (targetBankOf : Target → Option String) (rep : RetainReply) :
    stagePending (stageActs cfg runId idx n v targetBankOf rep) = [] := by
  cases hsn : stageNote? cfg runId idx n v targetBankOf with
  | none => simp [stageActs, hsn, stagePending]
  | some sn =>
    cases ho : settleRetain cfg.zdr rep <;>
      simp [stageActs, hsn, ho, stagePending, StageAct.intent?, List.filterMap, StageAct.terminal, stageSettledFact]

/-! ## Completed experience to domain staging (USER_STORIES 4.2.2; 0076 §§2–4)

The trusted caller supplies the project binding and the write-only staging grant,
not the writer. This step cannot promote, authorize another bank, or judge support
by examining prose. A candidate must refer to the completed experience. -/

structure DomainGrant where
  project : String
  reader : Config
  stage : StageConfig
  thresholds : MemoryRoute.RouteThresholds
  valid : thresholds.WellFormed
  today : Std.Time.PlainDate

/-- A staging destination must be explicitly granted and outside recall. -/
def destination (g : DomainGrant) (f : MemoryReflect.SessionFacts) : Option String := do
  guard (g.project == f.project && wellFormed g.project && !f.runId.isEmpty)
  guard (g.reader.on && g.stage.on && g.reader.zdr == g.stage.zdr)
  let bank ← g.reader.writeBank
  let p ← g.stage.stagePrefix
  guard (wellFormed p && wellFormed bank && g.reader.banks.contains bank)
  guard (g.stage.stageBanks.contains (stageBank p bank) && !g.reader.banks.contains (stageBank p bank))
  return bank

/-- The admitted note must survive redaction and canonical decoding unchanged.
    This is an additional check, not a substitute for the judge's secret decision. -/
def proposal (g : DomainGrant) (f : MemoryReflect.SessionFacts) (idx : Nat) (n : Note)
    (js : MemoryRoute.NoteJudgments) : Option MemoryPlan.Note := do
  let bank ← destination g f
  guard (MemoryReflect.reflectDue true f && n.evidence.all f.toNoteFacts.has)
  let v := MemoryRoute.verdict g.thresholds g.today [.domain] n js
  let routed := { n with bank := Target.domain }
  let sn ← stageNote? g.stage f.runId idx routed v (fun t => if t == .domain then some bank else none)
  guard (!g.reader.banks.contains sn.bank && MemoryNote.Note.decode sn.text == some routed)
  return sn

theorem proposal_disjoint (g : DomainGrant) (f : MemoryReflect.SessionFacts) (i : Nat) (n : Note)
    (js : MemoryRoute.NoteJudgments) (sn : MemoryPlan.Note) (h : proposal g f i n js = some sn) :
    sn.bank ∉ g.reader.banks ∧ MemoryNote.Note.decode sn.text = some {n with bank := Target.domain} := by
  simp [proposal, Option.bind_eq_some_iff, guard] at h
  grind

/-- Supervised end-of-run hook. The caller binds separately funded writer and
    judge ports and owns the run's exclusive journal. No direct live-bank write.
    A failed or undecodable answer cannot produce a write. A recorded reflection
    is never regenerated. Recovery of pending intents is a separate operation. -/
def reflectEnd {m : Type → Type} [Monad m] (g : DomainGrant)
    (runId brief project role report : String) (es : List Entry)
    (reflect : Json → m (Option String))
    (judge : MemoryReflect.SessionFacts → Note → m (Option MemoryRoute.NoteJudgments))
    (store : String → m Nat) (append : Entry → m Unit)
    (post : MemoryRun.PostM m) : m (List (String × RetainOutcome)) := do
  let f := MemoryReflect.factsOf runId brief project role report es
  if (destination g f).isNone || (MemoryReflect.replayReflectEffs true f es).isEmpty then return []
  let reply ← reflect (MemoryReflect.factsJson f)
  let notes := MemoryReflect.candidatesOf f (reply.getD "")
  let kind := if reply.isSome then MemoryReflect.reflectedKind else MemoryReflect.reflectFailedKind
  append (.record kind (Json.mkObj [("run_id", .str runId), ("candidates", toJson notes.length)]).compress)
  let mut results := []
  for (n, i) in notes.zipIdx do
    let some js ← judge f n | continue
    let some sn := proposal g f i n js | continue
    append (stageIntentRec sn (← store sn.text))
    let result ← MemoryRun.retain post ⟨true, g.stage.zdr, [sn.bank], some sn.bank⟩ sn
    append (stageSettledRec sn.key result)
    results := (sn.key, result) :: results
  return results.reverse

/-- No writer, judge or transport effect on replay after a recorded result. -/
theorem reflectEnd_recorded {m : Type → Type} [Monad m] [LawfulMonad m] (g : DomainGrant)
    (id brief project role report : String) (es : List Entry)
    (reflect : Json → m (Option String))
    (judge : MemoryReflect.SessionFacts → Note → m (Option MemoryRoute.NoteJudgments))
    (store : String → m Nat) (append : Entry → m Unit) (post : MemoryRun.PostM m)
    (h : MemoryReflect.hasReflectedFact es = true) :
    reflectEnd g id brief project role report es reflect judge store append post = pure [] := by
  simp [reflectEnd, MemoryReflect.replay_never_reflects _ _ _ h]

example : MemoryReflect.hasReflectedFact [.record MemoryReflect.reflectedKind "{}"] = true := by decide

/-! ## Non-vacuity witnesses -/

private def wRule : StageRule :=
  { rule := MemoryBanks.witnessRule
    stagePrefix := "lung-stage-" }

private def wNote : Note :=
  { statement := "given is reserved in Lean 4.35.0"
    appliesWhen := "naming parameters in LungSpec"
    targetRole := "engineer"
    doDifferently := "use supplied instead of given"
    evidenceHead := ⟨"run-7", .gate "tier1"⟩
    evidenceTail := []
    kind := .fact
    bank := .cls
    confidence := 900
    decays := .durable }

private def wTargetBankOf : Target → Option String
  | .cls => some "lung-class-coder"
  | .domain => some "lung-domain-lung"
  | .identity => none

private def wCfg : StageConfig :=
  { on := true
    zdr := false
    stagePrefix := some "lung-stage-"
    stageBanks := ["lung-stage-lung-class-coder", "lung-stage-lung-domain-lung"] }

private def wGrant : DomainGrant :=
  ⟨"p", ⟨true, false, ["domain-p"], some "domain-p"⟩, ⟨true, false, some "stage-", ["stage-domain-p"]⟩,
    .default, MemoryRoute.RouteThresholds.default_wellFormed, ⟨2026, 1, 1, by decide⟩⟩
private def wFacts : MemoryReflect.SessionFacts :=
  ⟨"run-7", "job", "p", "engineer", some .done, none, "", [⟨"tier1", false⟩], [], [], []⟩
private def wAnswers : MemoryRoute.NoteJudgments :=
  ⟨.answer 900, .answer 900, .answer 900, .answer 900, .answer 50, .answer 50,
    some (.choice "domain" [("domain", 1000)])⟩
#guard (proposal wGrant wFacts 0 wNote wAnswers).isSome
#guard (proposal wGrant {wFacts with runId := "other"} 0 wNote wAnswers).isNone
#guard (proposal wGrant wFacts 0 wNote {wAnswers with secret := .failed}).isNone
#guard (proposal {wGrant with reader := {wGrant.reader with banks := ["domain-p", "stage-domain-p"]}}
  wFacts 0 wNote wAnswers).isNone

#guard wRule.ok == true

example : (attach wRule.rule "lung").map (fun a =>
    !(a.banks.contains (stageBank wRule.stagePrefix "lung-class-coder")) &&
    !(a.banks.contains (stageBank wRule.stagePrefix "lung-domain-lung"))) = some true := by
  decide +kernel

example : (stageActs wCfg "run-7" 0 wNote (.write .domain) wTargetBankOf ⟨.retained "id-1", .attested⟩).length = 3 := by
  decide +kernel

example : stageActs wCfg "run-7" 0 wNote (.drop .secret) wTargetBankOf ⟨.retained "id-1", .attested⟩ = [] := by
  decide +kernel

example : stageActs { wCfg with on := false } "run-7" 0 wNote (.write .domain) wTargetBankOf ⟨.retained "id-1", .attested⟩ = [] := by
  decide +kernel

example : stageActs { wCfg with stagePrefix := none } "run-7" 0 wNote (.write .domain) wTargetBankOf ⟨.retained "id-1", .attested⟩ = [] := by
  decide +kernel

example : (stageReplayEffs ((stageActs wCfg "run-7" 0 wNote (.write .domain) wTargetBankOf ⟨.retained "id-1", .attested⟩).take 1)).length = 1 := by
  decide +kernel

example : stageReplayEffs (stageActs wCfg "run-7" 0 wNote (.write .domain) wTargetBankOf ⟨.retained "id-1", .attested⟩) = [] := by
  decide +kernel

end LungSpec.MemoryStage
