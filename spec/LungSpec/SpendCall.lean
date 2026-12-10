import LeanJson.Compat
import LungSpec.HttpPlan
import LungSpec.SpendRead
import LungSpec.JudgeRead
import VbmLlm.OpenAI.Response
/-! # LungSpec.SpendCall: what `Lung.Spend.afterReply` decides at a checkpoint, as pure functions (decision 0043, 0047)

`Lung.Spend.afterReply` is the interpreter of the money step: it reads the environment, makes one HTTP call and appends one audit record. What it still chose by itself at a checkpoint is here, as total functions of typed data:

* **One call's usage** (`usageOf`): the prompt, cached and completion token counts the provider reported (`0` for a count left out of a report it did make; `none` when no usage report at all).
* **The checkpoint state** (`state`): the four-key JSON object (`task`, `spent`, `allowance`, `recent`) handed to the judge.
* **The line a stop prints** (`stopSay`): the harness's diagnostic line for a typed stop reason.
* **Whether the call is made** (`callOf`): the substrate's deadline when it fits and is not zero, and `none` otherwise (the call is not made, and the judgement is `failed`, which extends the run). A bound that cannot be had is a typed `none`, never a default number.
* **The judgements of a reply** (`judgments`): the two answers of a decoded reply; with no reply, the reading of a reply that carries nothing (every question `failed`).
* **The usage the audit record carries** (`auditUsage`) and **the audit record itself** (`auditRecord`): the set `spend`, the answers, the usage of the reply (none, when no reply) and the hash of the state.
* **The decision after the answers** (`settle`): the extensions taken and the decision, from the two answers of the set.
* **The checkpoint/judge orchestration** (`Ctx`, `afterReplyM`, `ioAfterReply`, `ioAfterReplyC`): the monadic step after a reply over pure effect ports (`readConfig`, `sendJudge`, `readTrailPath`, `appendRecord`, `sha256Hex`) and the `IO` wrappers binding `JudgeRead.ioConfig`, `JudgeRead.ioSend`, `JudgeRead.ioTrailPath`, and `JudgeRead.ioAppendRecord` (with `ioAfterReplyC` taking a 5-argument `httpPostC` with cancel fd and filling `HttpPlan.cancelNone` in spec so `Lung.Spend.afterReply` needs no eta-expanded lambda).
* **Concrete `IO` / spec wrappers** (`ioRecentText`, `ioStopSay`, `ioIntentOf`, `ioStopOutcome`): direct spec-side wrappers so `Lung.Spend` is pure `abbrev`s.

Proved, each beside a non-vacuity witness: `usageOf_none`, `usageOf_some`, `state_keys`, `stopSay_eq`, `callOf_none`, `callOf_zero`, `callOf_some`, `callOf_none_iff`, `judgments_none`, `judgments_some`, `judgments_names`, `auditUsage_none`, `auditUsage_some`, `auditRecord_set`, `auditRecord_hash`, `settle_fst`, `settle_snd`, `settle_empty`, `settle_fuse`, `afterReplyM_none`, `afterReplyM_non_ask`, `afterReplyM_ask_no_bound`, `afterReplyM_ask_call_none`, `afterReplyM_ask_call_fuse`, `ioAfterReply_eq`, `ioAfterReply_none`, `ioAfterReply_non_ask`, `ioAfterReplyC_eq`, `ioAfterReplyC_none`, `ioAfterReplyC_non_ask`, `ioRecentText_eq`, `ioStopSay_eq`, `ioIntentOf_eq`, `ioStopOutcome_eq`, `ioStopOutcome_ok`.

Not proved: that the audit record's content or the judge's answers are right (those are the judge's and `LungSpec.JudgeRun`'s). -/
namespace LungSpec.SpendCall
open LeanJson.Compat LungSpec

/-! ## One call's usage, checkpoint state, and stop line -/

/-- **One call's usage as the spec reads it**: the prompt and cached tokens and the completion tokens the provider
reported. The reported cost is handed to `LungSpec.SpendRun.callCost` separately (it is the provider's own number); the
counts are what the route's prices are applied to when it reported none. `none` — no usage report at all — stays `none`:
a provider that reported neither a cost nor a token count has priced nothing, and `callCost` makes that `unpriced`
(`LungSpec.SpendRun.callCost_no_usage`) rather than a zero. A count the provider left out of a report it did make is `0`
for that arithmetic (it reported the call and not the count). -/
def usageOf (u : Option VbmLlm.OpenAI.Usage) : Option Spend.Usage :=
  match u with
  | none => none
  | some x =>
    some { prompt := x.promptTokens.getD 0
           cached := x.cachedTokens.getD 0
           completion := x.completionTokens.getD 0
           reported := none }

/-- No usage report stays `none`. -/
theorem usageOf_none : usageOf none = none := rfl

/-- A usage report maps its token counts (with `0` for omitted counts) and leaves `reported` as `none`. -/
theorem usageOf_some (x : VbmLlm.OpenAI.Usage) :
    usageOf (some x) = some
      { prompt := x.promptTokens.getD 0
        cached := x.cachedTokens.getD 0
        completion := x.completionTokens.getD 0
        reported := none } := rfl

example : usageOf none = none ∧
    usageOf (some ⟨some 10, some 5, none, some 2, none, none⟩) = some ⟨10, 2, 5, none⟩ := ⟨rfl, rfl⟩

/-- **The state a checkpoint's questions are asked about** (`LungSpec.SpendQuestions.stateKeys`): the item's intent (the
first message of the run, verbatim), what the run has spent and the allowance, as dollars the model reads, and `recent` —
the last events of the run as text. No code parses `recent`; it is what the judge reads (AGENTS.md: a decision never comes
from reading prose, and here the prose is the model's to read). -/
def state (intent : String) (spent allowance : Nat) (recent : String) : Json :=
  Json.mkObj
    [ (SpendQuestions.taskKey.name, Json.str intent)
    , (SpendQuestions.spentKey.name, Json.str (Money.toDecimal spent))
    , (SpendQuestions.allowanceKey.name, Json.str (Money.toDecimal allowance))
    , (SpendQuestions.recentKey.name, Json.str recent) ]

/-- **The state carries exactly the four keys** `LungSpec.SpendQuestions.stateKeys` names, each with what it says it
carries: the intent as it was given, and the two amounts as dollars. -/
theorem state_keys (intent : String) (spent allowance : Nat) (recent : String) :
    (state intent spent allowance recent).getObjVal? SpendQuestions.taskKey.name = .ok (Json.str intent) ∧
    (state intent spent allowance recent).getObjVal? SpendQuestions.spentKey.name
        = .ok (Json.str (Money.toDecimal spent)) ∧
    (state intent spent allowance recent).getObjVal? SpendQuestions.allowanceKey.name
        = .ok (Json.str (Money.toDecimal allowance)) ∧
    (state intent spent allowance recent).getObjVal? SpendQuestions.recentKey.name
        = .ok (Json.str recent) := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> simp +decide [state, SpendQuestions.taskKey, SpendQuestions.spentKey, SpendQuestions.allowanceKey, SpendQuestions.recentKey, Json.mkObj, Json.getObjVal?, SMap.ofList, SMap.insert, SMap.insertEntry, SMap.empty, SMap.get?, SMap.lookup, pure, Except.pure]

example : (state "fix bug" 0 1000000000000 "user: hi").getObjVal? "task" = .ok (Json.str "fix bug") :=
  (state_keys "fix bug" 0 1000000000000 "user: hi").1

/-- **The line a stop prints**, once: the harness's own words for the end it is recording, on stderr with the other
diagnostics (the run's end itself is the journal's typed outcome, `LungSpec.SpendRun.stopOutcome`). -/
def stopSay (r : Spend.StopReason) : String :=
  s!"[spend] the run stops: {SpendRun.stopReason r}"

/-- Each stop line carries the spec's `SpendRun.stopReason`. -/
theorem stopSay_eq (r : Spend.StopReason) :
    stopSay r = "[spend] the run stops: " ++ SpendRun.stopReason r := rfl

example : stopSay .fuse = "[spend] the run stops: the run reached its fuse: the money ceiling nothing extends (LUNG_FUSE_USD)" := by decide +kernel

/-! ## Whether the call is made -/

/-- **The bound the call is made with**: the deadline when it fits and is not zero; `none` when it does not fit or is zero, and the call is then not made. -/
def callOf (d : Option UInt32) : Option UInt32 :=
  if SpendRead.bound d = 0 then none else some (SpendRead.bound d)

/-- A deadline that does not fit makes no call. -/
theorem callOf_none : callOf none = none := by
  simp [callOf, SpendRead.bound]

/-- A deadline of zero makes no call. -/
theorem callOf_zero : callOf (some 0) = none := by
  simp [callOf, SpendRead.bound]

/-- A deadline that fits and is not zero is the bound of the call, unchanged. -/
theorem callOf_some (b : UInt32) (h : b ≠ 0) : callOf (some b) = some b := by
  simp [callOf, SpendRead.bound, h]

/-- The call is not made exactly when the bound the substrate would be given is `0` (`SpendRead.bound`). -/
theorem callOf_none_iff (d : Option UInt32) : callOf d = none ↔ SpendRead.bound d = 0 := by
  unfold callOf
  by_cases h : SpendRead.bound d = 0 <;> simp [h]

example : callOf (some 5) = some 5 ∧ callOf (some 0) = none ∧ callOf none = none := by decide

/-! ## The judgements of a reply -/

/-- **The judgements of a checkpoint**: the two answers of the reply, `failed` for each the reply did not give; with no reply at all, the same reading of a reply that carries nothing, which is `failed` for both. -/
def judgments (reply : Option Json) : List (String × Judge.Judgment) :=
  match reply with
  | none => JudgeRun.judgmentsOf "" (Json.mkObj []) SpendRun.questions
  | some r => JudgeRun.judgmentsOf "" r SpendRun.questions

/-- No reply is the reading of an empty one. -/
theorem judgments_none : judgments none = JudgeRun.judgmentsOf "" (Json.mkObj []) SpendRun.questions := rfl

/-- A reply is read as it is. -/
theorem judgments_some (r : Json) : judgments (some r) = JudgeRun.judgmentsOf "" r SpendRun.questions := rfl

/-- Whatever the reply, one entry per question of the checkpoint, none invented, none dropped. -/
theorem judgments_names (reply : Option Json) : (judgments reply).map Prod.fst = ["progress", "success"] := by
  cases reply <;> simp [judgments, JudgeRun.judgmentsOf_names] <;> decide +kernel

example : (judgments none).map Prod.fst = ["progress", "success"] := judgments_names none

/-! ## The audit record of the call -/

/-- **The usage the record carries**: what the reply says about itself; nothing (`{}`) when the call produced no reply. -/
def auditUsage (reply : Option Json) : JudgeRun.Usage :=
  match reply with
  | none => {}
  | some r => JudgeRun.usageOf r

/-- A call with no reply reports no usage. -/
theorem auditUsage_none : auditUsage none = {} := rfl

/-- A reply reports its own usage. -/
theorem auditUsage_some (r : Json) : auditUsage (some r) = JudgeRun.usageOf r := rfl

/-- **The audit record of a checkpoint's call**: the set `spend`, the answers, the usage and the hash of the state (never the state itself). -/
def auditRecord (stateHash : String) (js : List (String × Judge.Judgment)) (reply : Option Json) : Json :=
  JudgeRun.record "spend" (some stateHash) js (auditUsage reply)

/-- The record names the set `spend`. -/
theorem auditRecord_set (h : String) (js : List (String × Judge.Judgment)) (reply : Option Json) :
    (auditRecord h js reply).getObjVal? "set" = .ok (Json.str "spend") :=
  JudgeRun.record_set "spend" (some h) js (auditUsage reply)

/-- The record carries the hash it was given. -/
theorem auditRecord_hash (h : String) (js : List (String × Judge.Judgment)) (reply : Option Json) :
    (auditRecord h js reply).getObjVal? "state_hash" = .ok (Json.str h) :=
  JudgeRun.record_stateHash "spend" h js (auditUsage reply)

/-- A call that made no reply records no cost: `null`, never `0`. -/
example (h : String) (js : List (String × Judge.Judgment)) :
    (auditRecord h js none).getObjVal? "cost_pico" = .ok Json.null := by
  unfold auditRecord auditUsage JudgeRun.record
  exact Records.mkObj_get _ ["set", "answers", "model", "cost_pico", "input_tokens", "output_tokens", "state_hash"]
    rfl (by decide) (k := "cost_pico") (v := Json.null) (by simp [JudgeRun.numOrNull])

/-! ## The decision after the answers -/

/-- **The decision after the checkpoint's answers**: the extensions taken after it and the decision, from the set's two answers (`failed` for one it did not give). -/
def settle (t : Judge.Thresholds) (st : SpendRun.Settings) (k : Nat) (a : Spend.Account)
    (js : List (String × Judge.Judgment)) : Nat × Spend.Step :=
  let decided := SpendRun.resolve t st k a (SpendRead.progressOf js) (SpendRead.successOf js)
  (SpendRead.nextK k decided, decided)

/-- The extensions taken are `SpendRead.nextK` of the decision. -/
theorem settle_fst (t : Judge.Thresholds) (st : SpendRun.Settings) (k : Nat) (a : Spend.Account)
    (js : List (String × Judge.Judgment)) :
    (settle t st k a js).1 = SpendRead.nextK k (settle t st k a js).2 := rfl

/-- The decision is `SpendRun.resolve` over the set's two answers. -/
theorem settle_snd (t : Judge.Thresholds) (st : SpendRun.Settings) (k : Nat) (a : Spend.Account)
    (js : List (String × Judge.Judgment)) :
    (settle t st k a js).2 = SpendRun.resolve t st k a (SpendRead.progressOf js) (SpendRead.successOf js) := rfl

/-- **A checkpoint that got no answers extends the run** (below the fuse, with every cost known): the fuse is the backstop. -/
theorem settle_empty (t : Judge.Thresholds) (st : SpendRun.Settings) (k : Nat) (a : Spend.Account)
    (hu : a.unknown = false) (hf : ¬ st.fuse ≤ a.spent) : settle t st k a [] = (k + 1, .extend) := by
  have hp : SpendRead.progressOf [] = .failed := SpendRead.progressOf_absent [] rfl
  have hs : SpendRead.successOf [] = .failed := SpendRead.successOf_absent [] rfl
  unfold settle
  rw [hp, hs, SpendRun.resolve_failed t st k a .failed hu hf]
  rfl

/-- **The fuse stops whatever the answers are**. -/
theorem settle_fuse (t : Judge.Thresholds) (st : SpendRun.Settings) (k : Nat) (a : Spend.Account)
    (js : List (String × Judge.Judgment)) (hu : a.unknown = false) (hf : st.fuse ≤ a.spent) :
    (settle t st k a js).2 = .stop .fuse := by
  rw [settle_snd]
  exact SpendRun.resolve_fuse t st k a _ _ hu hf

-- the hypotheses of `settle_empty` can hold: nothing spent, a fuse of one picodollar
example : settle Judge.Thresholds.default ⟨1, 1, none⟩ 0 ⟨0, 0, 0, false⟩ [] = (1, .extend) :=
  settle_empty _ _ _ _ rfl (by decide)

-- the hypotheses of `settle_fuse` can hold: an account at the fuse
example : (settle Judge.Thresholds.default ⟨1, 1, none⟩ 0 ⟨1, 1, 1, false⟩ []).2 = .stop .fuse :=
  settle_fuse _ _ _ _ _ rfl (by decide)

/-! ## Checkpoint and judge orchestration -/

/-- **The run's money, as the handler keeps it**: the spec's `Account` (exact picodollars, the last call's cost, whether a
cost became unknowable) and the number of extensions the judge has granted so far (`k`, from which the checkpoint is
computed: `Spend.Limits.checkpoint`). -/
structure Ctx where
  /-- The exact account: what the run has spent, in picodollars. -/
  account : Spend.Account := ⟨0, 0, 0, false⟩
  /-- The extensions taken so far: `Spend.plan` reads the checkpoint from it. -/
  k : Nat := 0
  deriving DecidableEq, Repr

/-- **The money a run starts with**: nothing spent, no call yet, no extension. -/
def Ctx.initial : Ctx := ⟨⟨0, 0, 0, false⟩, 0⟩

/-- **What the run does after one reply, over pure effect ports**: when `settings` is `none`, returns `(c, SpendRead.idle)`;
otherwise records the reply's cost via `SpendRun.afterReply`, and when `SpendRead.askOf step.plan = some ()`, reads the
judge config, asks the judge if `callOf cfg.deadline = some bound` (appending the audit record), and settles the
decision via `settle`. -/
def afterReplyM {m : Type → Type} [Monad m]
    (readConfig : m JudgeRead.Config)
    (sendJudge : String → String → UInt32 → Option String → m (Option Json))
    (readTrailPath : m String)
    (appendRecord : String → Json → m Unit)
    (sha256Hex : String → String)
    (settings : Option SpendRun.Settings) (c : Ctx) (intent recent : String)
    (usage : Option Spend.Usage) (reported : Option LeanJson.Number) : m (Ctx × Spend.Step) := do
  let some st := settings | return (c, SpendRead.idle)
  let step := SpendRun.afterReply st c.k c.account usage reported
  match SpendRead.askOf step.plan with
  | some _ =>
    let cfg ← readConfig
    let js ← match callOf cfg.deadline with
      | none => pure (judgments none)
      | some bound => do
        let st' := state intent step.account.spent st.allowance recent
        let reply ← sendJudge cfg.url cfg.key bound (JudgeRead.requestFor cfg.model cfg.key (some st') SpendRun.questions)
        appendRecord (← readTrailPath) (auditRecord (sha256Hex st'.compress) (judgments reply) reply)
        pure (judgments reply)
    let (k, decided) := settle Judge.Thresholds.default st c.k step.account js
    return ({ account := step.account, k }, decided)
  | none => return ({ account := step.account, k := c.k }, step.plan)

/-- When `settings` is `none`, `afterReplyM` performs no effects, keeps `c` unchanged, and returns `SpendRead.idle`. -/
theorem afterReplyM_none {m : Type → Type} [Monad m]
    (readConfig : m JudgeRead.Config)
    (sendJudge : String → String → UInt32 → Option String → m (Option Json))
    (readTrailPath : m String)
    (appendRecord : String → Json → m Unit)
    (sha256Hex : String → String)
    (c : Ctx) (intent recent : String) (usage : Option Spend.Usage) (reported : Option LeanJson.Number) :
    afterReplyM readConfig sendJudge readTrailPath appendRecord sha256Hex none c intent recent usage reported =
      pure (c, SpendRead.idle) := rfl

/-- When `step.plan ≠ .ask`, `afterReplyM` performs no judge effects, keeps `c.k`, and returns `step.plan`. -/
theorem afterReplyM_non_ask {m : Type → Type} [Monad m]
    (readConfig : m JudgeRead.Config)
    (sendJudge : String → String → UInt32 → Option String → m (Option Json))
    (readTrailPath : m String)
    (appendRecord : String → Json → m Unit)
    (sha256Hex : String → String)
    (st : SpendRun.Settings) (c : Ctx) (intent recent : String)
    (usage : Option Spend.Usage) (reported : Option LeanJson.Number)
    (hna : (SpendRun.afterReply st c.k c.account usage reported).plan ≠ .ask) :
    afterReplyM readConfig sendJudge readTrailPath appendRecord sha256Hex (some st) c intent recent usage reported =
      let step := SpendRun.afterReply st c.k c.account usage reported
      pure ({ account := step.account, k := c.k }, step.plan) := by
  have hask : SpendRead.askOf (SpendRun.afterReply st c.k c.account usage reported).plan = none := by
    simp [SpendRead.askOf, hna]
  simp [afterReplyM, hask]

/-- When `step.plan = .ask` and `callOf cfg.deadline = none`, no HTTP call or audit append runs, and `settle` runs on
`judgments none` (which extends below the fuse when costs are known). -/
theorem afterReplyM_ask_no_bound {m : Type → Type} [Monad m] [LawfulMonad m]
    (cfg : JudgeRead.Config) (hcall : callOf cfg.deadline = none)
    (sendJudge : String → String → UInt32 → Option String → m (Option Json))
    (readTrailPath : m String)
    (appendRecord : String → Json → m Unit)
    (sha256Hex : String → String)
    (st : SpendRun.Settings) (c : Ctx) (intent recent : String)
    (usage : Option Spend.Usage) (reported : Option LeanJson.Number)
    (hask : (SpendRun.afterReply st c.k c.account usage reported).plan = .ask) :
    afterReplyM (pure cfg) sendJudge readTrailPath appendRecord sha256Hex (some st) c intent recent usage reported =
      let step := SpendRun.afterReply st c.k c.account usage reported
      let (k, decided) := settle Judge.Thresholds.default st c.k step.account (judgments none)
      pure ({ account := step.account, k }, decided) := by
  have hask' : SpendRead.askOf (SpendRun.afterReply st c.k c.account usage reported).plan = some () :=
    (SpendRead.askOf_iff _).mpr hask
  simp [afterReplyM, hask', hcall]

/-- When `step.plan = .ask`, `callOf cfg.deadline = some bound`, and `sendJudge` returns `none`, `afterReplyM` appends the
fail-closed audit record and settles on `judgments none`. -/
theorem afterReplyM_ask_call_none {m : Type → Type} [Monad m] [LawfulMonad m]
    (cfg : JudgeRead.Config) (bound : UInt32) (hcall : callOf cfg.deadline = some bound)
    (trail : String) (appendRecord : String → Json → m Unit) (sha256Hex : String → String)
    (st : SpendRun.Settings) (c : Ctx) (intent recent : String)
    (usage : Option Spend.Usage) (reported : Option LeanJson.Number)
    (hask : (SpendRun.afterReply st c.k c.account usage reported).plan = .ask) :
    afterReplyM (pure cfg) (fun _ _ _ _ => pure none) (pure trail) appendRecord sha256Hex
        (some st) c intent recent usage reported =
      (do
        let step := SpendRun.afterReply st c.k c.account usage reported
        let st' := state intent step.account.spent st.allowance recent
        appendRecord trail (auditRecord (sha256Hex st'.compress) (judgments none) none)
        let (k, decided) := settle Judge.Thresholds.default st c.k step.account (judgments none)
        pure ({ account := step.account, k }, decided)) := by
  have hask' : SpendRead.askOf (SpendRun.afterReply st c.k c.account usage reported).plan = some () :=
    (SpendRead.askOf_iff _).mpr hask
  simp [afterReplyM, hask', hcall]

/-- At or past the fuse, `afterReplyM` settles to `.stop .fuse` even when the plan asks and the judge returns `none`. -/
theorem afterReplyM_ask_call_fuse
    (cfg : JudgeRead.Config) (bound : UInt32) (hcall : callOf cfg.deadline = some bound)
    (trail : String) (sha256Hex : String → String)
    (st : SpendRun.Settings) (c : Ctx) (intent recent : String)
    (usage : Option Spend.Usage) (reported : Option LeanJson.Number)
    (hask : (SpendRun.afterReply st c.k c.account usage reported).plan = .ask)
    (hu : (SpendRun.afterReply st c.k c.account usage reported).account.unknown = false)
    (hf : st.fuse ≤ (SpendRun.afterReply st c.k c.account usage reported).account.spent) :
    (Id.run (afterReplyM (m := Id) (pure cfg) (fun _ _ _ _ => pure none) (pure trail)
      (fun _ _ => pure ()) sha256Hex (some st) c intent recent usage reported)).2 = .stop .fuse := by
  rw [afterReplyM_ask_call_none cfg bound hcall trail (fun _ _ => pure ()) sha256Hex st c intent recent usage reported hask]
  exact settle_fuse Judge.Thresholds.default st c.k _ (judgments none) hu hf

/-! ## Non-vacuity witnesses -/

example : Id.run (afterReplyM (m := Id) (pure ⟨"m", "u", "k", 0⟩) (fun _ _ _ _ => none)
    (pure "/t") (fun _ _ => ()) (fun _ => "h") none Ctx.initial "task" "recent" none none) =
    (Ctx.initial, SpendRead.idle) := rfl

example : Id.run (afterReplyM (m := Id) (pure ⟨"m", "u", "k", 0⟩) (fun _ _ _ _ => none)
    (pure "/t") (fun _ _ => ()) (fun _ => "h") (some ⟨100, 1000, none⟩) Ctx.initial "task" "recent" none (some ⟨false, .zero, none, none⟩)) =
    ({ account := ⟨0, 1, 0, false⟩, k := 0 }, .continue) := by decide +kernel

example : Id.run (afterReplyM (m := Id) (pure ⟨"m", "u", "k", 0⟩) (fun _ _ _ _ => none)
    (pure "/t") (fun _ _ => ()) (fun _ => "h") (some ⟨100, 1000, none⟩) ⟨⟨95, 1, 10, false⟩, 0⟩ "task" "recent" (some ⟨0, 0, 0, some 5⟩) none) =
    ({ account := ⟨100, 2, 5, false⟩, k := 1 }, .extend) := by decide +kernel

example : Id.run (afterReplyM (m := Id) (pure ⟨"m", "u", "k", 5000⟩) (fun _ _ _ _ => none)
    (pure "/t") (fun _ _ => ()) (fun _ => "h") (some ⟨100, 1000, none⟩) ⟨⟨95, 1, 10, false⟩, 0⟩ "task" "recent" (some ⟨0, 0, 0, some 5⟩) none) =
    ({ account := ⟨100, 2, 5, false⟩, k := 1 }, .extend) := by decide +kernel

example : (Id.run (afterReplyM (m := Id) (pure ⟨"m", "u", "k", 5000⟩) (fun _ _ _ _ => none)
    (pure "/t") (fun _ _ => ()) (fun _ => "h") (some ⟨100, 100, none⟩) ⟨⟨100, 10, 1, false⟩, 0⟩ "task" "recent" none (some ⟨false, .zero, none, none⟩))).2 =
    .stop .fuse := by decide +kernel

/-! ## Concrete `IO` and spec-side wrappers (`ioAfterReply`, `ioRecentText`, `ioStopSay`, `ioIntentOf`, `ioStopOutcome`) -/

/-- **Concrete `IO` money step after one reply**, binding `JudgeRead.ioConfig`, `JudgeRead.ioSend`, `JudgeRead.ioTrailPath`,
and `JudgeRead.ioAppendRecord` over the supplied `httpPost`, `appendDurable`, and `sha256Hex` ports to `afterReplyM`. -/
def ioAfterReply
    (httpPost : String → String → String → UInt32 → IO String)
    (appendDurable : String → ByteArray → IO Unit)
    (sha256Hex : String → String)
    (settings : Option SpendRun.Settings) (c : Ctx) (intent recent : String)
    (usage : Option Spend.Usage) (reported : Option LeanJson.Number) : IO (Ctx × Spend.Step) :=
  afterReplyM
    JudgeRead.ioConfig
    (JudgeRead.ioSend httpPost)
    JudgeRead.ioTrailPath
    (JudgeRead.ioAppendRecord appendDurable)
    sha256Hex
    settings c intent recent usage reported

/-- **Concrete `IO` money step after one reply** over a 5-argument `httpPostC` port (taking a cancel fd), passing
`HttpPlan.cancelNone` in the spec so `Lung.Spend.afterReply` needs no eta-expanded lambda. -/
def ioAfterReplyC
    (httpPostC : String → String → String → UInt32 → UInt32 → IO String)
    (appendDurable : String → ByteArray → IO Unit)
    (sha256Hex : String → String)
    (settings : Option SpendRun.Settings) (c : Ctx) (intent recent : String)
    (usage : Option Spend.Usage) (reported : Option LeanJson.Number) : IO (Ctx × Spend.Step) :=
  ioAfterReply
    (fun url key body timeoutMs => httpPostC url key body timeoutMs HttpPlan.cancelNone)
    appendDurable sha256Hex settings c intent recent usage reported

/-- **The last events of the run, as text for the model to read**: delegates to `SpendRead.recentText`. -/
def ioRecentText (msgs : Array Stored.Msg) : String :=
  SpendRead.recentText msgs

/-- **The line a stop prints**, once: delegates to `stopSay`. -/
def ioStopSay (r : Spend.StopReason) : String :=
  stopSay r

/-- **The item's intent, as a run's own journal holds it**: delegates to `SpendRead.intentOf`. -/
def ioIntentOf (texts : Array String) (evs : List System.SEvent) : String :=
  SpendRead.intentOf texts evs

/-- **The stop, as the run's end**: delegates to `SpendRun.stopOutcome`. -/
def ioStopOutcome (r : Spend.StopReason) : VbmWork.Outcome :=
  SpendRun.stopOutcome r

/-- `ioAfterReply` delegates directly to `afterReplyM` with `JudgeRead` `IO` ports. -/
theorem ioAfterReply_eq
    (httpPost : String → String → String → UInt32 → IO String)
    (appendDurable : String → ByteArray → IO Unit)
    (sha256Hex : String → String)
    (settings : Option SpendRun.Settings) (c : Ctx) (intent recent : String)
    (usage : Option Spend.Usage) (reported : Option LeanJson.Number) :
    ioAfterReply httpPost appendDurable sha256Hex settings c intent recent usage reported =
      afterReplyM
        JudgeRead.ioConfig
        (JudgeRead.ioSend httpPost)
        JudgeRead.ioTrailPath
        (JudgeRead.ioAppendRecord appendDurable)
        sha256Hex
        settings c intent recent usage reported := rfl

/-- When `settings` is `none`, `ioAfterReply` performs no effects, keeps `c` unchanged, and returns `SpendRead.idle`. -/
theorem ioAfterReply_none
    (httpPost : String → String → String → UInt32 → IO String)
    (appendDurable : String → ByteArray → IO Unit)
    (sha256Hex : String → String)
    (c : Ctx) (intent recent : String)
    (usage : Option Spend.Usage) (reported : Option LeanJson.Number) :
    ioAfterReply httpPost appendDurable sha256Hex none c intent recent usage reported =
      pure (c, SpendRead.idle) := rfl

/-- When `step.plan ≠ .ask`, `ioAfterReply` performs no judge effects, keeps `c.k`, and returns `step.plan`. -/
theorem ioAfterReply_non_ask
    (httpPost : String → String → String → UInt32 → IO String)
    (appendDurable : String → ByteArray → IO Unit)
    (sha256Hex : String → String)
    (st : SpendRun.Settings) (c : Ctx) (intent recent : String)
    (usage : Option Spend.Usage) (reported : Option LeanJson.Number)
    (hna : (SpendRun.afterReply st c.k c.account usage reported).plan ≠ .ask) :
    ioAfterReply httpPost appendDurable sha256Hex (some st) c intent recent usage reported =
      let step := SpendRun.afterReply st c.k c.account usage reported
      pure ({ account := step.account, k := c.k }, step.plan) :=
  afterReplyM_non_ask _ _ _ _ _ st c intent recent usage reported hna

/-- `ioAfterReplyC` delegates directly to `ioAfterReply` with `HttpPlan.cancelNone`. -/
theorem ioAfterReplyC_eq
    (httpPostC : String → String → String → UInt32 → UInt32 → IO String)
    (appendDurable : String → ByteArray → IO Unit)
    (sha256Hex : String → String)
    (settings : Option SpendRun.Settings) (c : Ctx) (intent recent : String)
    (usage : Option Spend.Usage) (reported : Option LeanJson.Number) :
    ioAfterReplyC httpPostC appendDurable sha256Hex settings c intent recent usage reported =
      ioAfterReply
        (fun url key body timeoutMs => httpPostC url key body timeoutMs HttpPlan.cancelNone)
        appendDurable sha256Hex settings c intent recent usage reported := rfl

/-- When `settings` is `none`, `ioAfterReplyC` performs no effects, keeps `c` unchanged, and returns `SpendRead.idle`. -/
theorem ioAfterReplyC_none
    (httpPostC : String → String → String → UInt32 → UInt32 → IO String)
    (appendDurable : String → ByteArray → IO Unit)
    (sha256Hex : String → String)
    (c : Ctx) (intent recent : String)
    (usage : Option Spend.Usage) (reported : Option LeanJson.Number) :
    ioAfterReplyC httpPostC appendDurable sha256Hex none c intent recent usage reported =
      pure (c, SpendRead.idle) := rfl

/-- When `step.plan ≠ .ask`, `ioAfterReplyC` performs no judge effects, keeps `c.k`, and returns `step.plan`. -/
theorem ioAfterReplyC_non_ask
    (httpPostC : String → String → String → UInt32 → UInt32 → IO String)
    (appendDurable : String → ByteArray → IO Unit)
    (sha256Hex : String → String)
    (st : SpendRun.Settings) (c : Ctx) (intent recent : String)
    (usage : Option Spend.Usage) (reported : Option LeanJson.Number)
    (hna : (SpendRun.afterReply st c.k c.account usage reported).plan ≠ .ask) :
    ioAfterReplyC httpPostC appendDurable sha256Hex (some st) c intent recent usage reported =
      let step := SpendRun.afterReply st c.k c.account usage reported
      pure ({ account := step.account, k := c.k }, step.plan) :=
  ioAfterReply_non_ask _ appendDurable sha256Hex st c intent recent usage reported hna

/-- `ioRecentText` equals `SpendRead.recentText`. -/
theorem ioRecentText_eq (msgs : Array Stored.Msg) :
    ioRecentText msgs = SpendRead.recentText msgs := rfl

/-- `ioStopSay` equals `stopSay`. -/
theorem ioStopSay_eq (r : Spend.StopReason) :
    ioStopSay r = stopSay r := rfl

/-- `ioIntentOf` equals `SpendRead.intentOf`. -/
theorem ioIntentOf_eq (texts : Array String) (evs : List System.SEvent) :
    ioIntentOf texts evs = SpendRead.intentOf texts evs := rfl

/-- `ioStopOutcome` equals `SpendRun.stopOutcome`. -/
theorem ioStopOutcome_eq (r : Spend.StopReason) :
    ioStopOutcome r = SpendRun.stopOutcome r := rfl

/-- Every stop outcome is a well-formed `blocked` outcome. -/
theorem ioStopOutcome_ok (r : Spend.StopReason) :
    (ioStopOutcome r).tag = VbmWork.Tag.blocked ∧ (ioStopOutcome r).ok = true :=
  let h := SpendRun.stopOutcome_ok r
  ⟨h.1, h.2.1⟩

/-- Non-vacuity witness: `ioAfterReply_none`, `ioAfterReplyC_none`, `ioRecentText_eq`, `ioStopSay_eq`, `ioIntentOf_eq`, and `ioStopOutcome_ok` hold on concrete inputs. -/
example (httpPost : String → String → String → UInt32 → IO String)
    (httpPostC : String → String → String → UInt32 → UInt32 → IO String)
    (appendDurable : String → ByteArray → IO Unit)
    (sha256Hex : String → String) :
    ioAfterReply httpPost appendDurable sha256Hex none Ctx.initial "task" "recent" none none =
      pure (Ctx.initial, SpendRead.idle) ∧
    ioAfterReplyC httpPostC appendDurable sha256Hex none Ctx.initial "task" "recent" none none =
      pure (Ctx.initial, SpendRead.idle) ∧
    ioRecentText #[] = SpendRead.recentText #[] ∧
    ioStopSay .fuse = "[spend] the run stops: " ++ SpendRun.stopReason .fuse ∧
    ioIntentOf #[] [] = "" ∧
    (ioStopOutcome .fuse).tag = VbmWork.Tag.blocked ∧
    (ioStopOutcome .fuse).ok = true :=
  ⟨ioAfterReply_none httpPost appendDurable sha256Hex Ctx.initial "task" "recent" none none,
   ioAfterReplyC_none httpPostC appendDurable sha256Hex Ctx.initial "task" "recent" none none,
   ioRecentText_eq #[],
   ioStopSay_eq .fuse,
   ioIntentOf_eq #[] [],
   (ioStopOutcome_ok .fuse).1,
   (ioStopOutcome_ok .fuse).2⟩

end LungSpec.SpendCall
