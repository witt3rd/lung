import LungSpec.WireRequest
/-! # The cache marker of a request: which history message carries it, and never a tail (`--cache` / `Route.cache`, decision 0002)

A provider caches a prompt prefix **only when the request asks it to** — Anthropic models, through OpenRouter, want `cache_control: {"type": "ephemeral"}` on one content part — and re-bills the
whole prompt on every call while the request carries no marker: measured 2026-11-10, a 25-call run on a frontier model cost $5.27 in 21 minutes and read **0 cached tokens**. A provider that
caches implicitly (deepseek, OpenAI) needs no marker at all. Which of the two a route is, is **data about the route**: the host registry's `cache` value for a class (`pool/README.md`). Nothing
here, and nothing anywhere else, reads a model or a provider name to decide it.

This module decides, as a pure function, **which message of a request carries the marker**: the LAST message of the **history** that the pinned library can mark
(`VbmLlm.OpenAI.lastMarkable`, `markable`), where the history is the system message plus the rendered context — and **never** the request's closing tail
(`LungSpec.ModelPlan.requestMsgs`'s closing message, `LungSpec.Reply.requestTailK`) nor the ephemeral notice the handler pushes after it. A message can carry a marker when it has text
(`VbmLlm.OpenAI.msgText`): an assistant turn of tool calls only has no content part to carry one.

The library's marker functions are definitions (`VbmLlm.OpenAI.Request`); its theorems about them live in `VbmLlmProofs`, which lung never imports (it may use `Std` and `Lean`, and nothing of
it is linked here). What this module needs of them it states again and proves here, from the library's own definitions (`lastMarkable_cons` … `lastMarkable_none_iff`, `encodeMessagesFrom_none`,
`encodeMessagesFrom_lt`, `messageAt_marked`/`messageAt_plain`, `marked_content`, `plain_content`); the two are the same statements, and `docs/trust-ledger.md` counts the library's copy as the
pinned library's own proof.

* **The setting is a closed set** (`Setting`, `values`, `Setting.word`, `ofVar`): unset or empty is off, `breakpoint` is on, and any other value is a usage error naming the set — never a
  silent off (`ofVar_closed`, `ofVar_refused`, `verdict_iff`). A class the router chose may name the value in the host's registry (`Route.ofValue`, `Route.members`, `route_exports`), and
  `Lung.Models.Route.cache` / `--cache` carries it as route data (no longer exported as an environment variable).
* **Off is today's request, byte for byte** (`cacheAt_off`, `encodeWith_none`, `encode_off`): no marker request is made, and a request encoded with no marker request is the plain encoding.
* **The index** (`markIndex`, `markIndex_spec`, `markIndex_some_markable`, `markIndex_no_later`, `markIndex_none_iff`, `markIndex_lt_length`): `none` for an empty history or one whose
  messages cannot carry a marker; otherwise a message OF the history, which can carry one, past which no message of the history can.
* **No tail message is ever marked** (`fullMsgs_append`, `tail_after_history`, `no_tail_marked`): the request's messages are the history followed by the tail, the index is inside the
  history, and the message at that index of the whole request is the history's own.
* **No message's text changes** (`no_text_changes`, `no_text_changes_witness`): the marked message's content is the one-part array carrying the very text its plain content carried
  (`VbmLlm.OpenAI.markedContent`), every other message is written exactly as without the marker (`encodeMessagesFrom_lt` writes the marked one in its own place, so no message is added,
  dropped or reordered), so the prompt the provider reads is the same text in the same order (decision 0002's byte-for-byte extension holds for the content). The bytes of a marked
  request are of course not the plain request's: the one message's content is an array where it was a string (`marked_not_plain`).
* **The marker moves between two requests of one run** (`index_is_new`, `marker_moves`): where the second request's history extends the first's and its marker request is at or past the
  prefix, the two indices differ (the first's marked message is not the one the second marks) and the second's marked message is one of the new messages.

`LungSpec.RunLimits.cacheOf` reads the setting from `Lung.Models.Route.cache` (passed via `--cache` on `lung-agent`, or route data in `Lung.Models.Route`), `Limits.cache` is where a journal records the setting it had, and
`Lung.Interp.callModel` (impl/Lung/ModelCall.lean) marks the index this module computes over the HISTORY it built. The registry rule (`Route`) is stated here and carried in
`Lung.Models.Route.cache` where the class is known (replacing the former launcher env-var export).

What is **not** proved: that a provider honours the marker (a boundary, `docs/limits.md`); that the handler passes the index and the history this module computes — that is
`Lung.Interp.callModel`'s wiring, and `scripts/test_cache_mark.sh` checks the bodies the provider was shown, byte for byte, with the marker moving and never on the tail; that
`String.fromUTF8?` of a printed body is the body (`VbmLlm.OpenAI` and `vbm-json` prove the printing, `WireRequest`'s header states the same limitation). `fullMsgs` is the SHAPE the
handler's messages have (history, then the closing message, then the ephemeral notice: `ModelCall`'s `msgs`); the theorems are about that shape, not about the handler using it. -/
namespace LungSpec.CacheMark
open VbmLlm.OpenAI LeanJson LungSpec

/-! The library's definitions this module reasons about, at the names they are used by. -/
abbrev message := WireRequest.message
abbrev Request := VbmLlm.OpenAI.Request
abbrev RequestMessage := VbmLlm.OpenAI.RequestMessage

/-! ## The setting: `--cache` / `Route.cache`, a closed set -/

/-- The routes that take a cache marker: a marker's own name. A route that caches implicitly needs nothing (unset), and a word outside the set is refused, never ignored. -/
inductive Setting where
  /-- `cache_control: {"type":"ephemeral"}` on the last markable message of the history. -/
  | breakpoint
  deriving Repr, DecidableEq

/-- The words of the setting: the settings, each spelled once. A value outside this list (other than unset or empty) is a usage error. -/
def values : List String := ["breakpoint"]

/-- The word of a setting: the value of `--cache` or `Route.cache` that means it. -/
def Setting.word : Setting → String
  | .breakpoint => "breakpoint"

/-- **Every setting is a word of the list**: the refusal (`usageSay`) names the set the variable takes, and no setting is missing from it. The list itself has no duplicate word
(`values_nodup`), and `ofVar` reads exactly the words `values` holds (`ofVar_closed`). -/
theorem values_complete (s : Setting) : s.word ∈ values := by cases s <;> decide

theorem values_nodup : values.Nodup := by decide

/-- **The setting a `--cache` / `Route.cache` value names**: `none` for an unset or empty value and for the word of the set (as `some`), and a refusal (nothing) for anything else. -/
def ofVar : Option String → Option (Option Setting)
  | none => some none
  | some "" => some none
  | some "breakpoint" => some (some .breakpoint)
  | some _ => none

/-- **Unset or empty is off**: a run that does not pass `--cache` (or whose route has no `cache`) sends today's request. -/
theorem ofVar_unset : ofVar none = some none := rfl

theorem ofVar_empty : ofVar (some "") = some none := rfl

/-- **The one value of the set turns it on.** -/
theorem ofVar_breakpoint : ofVar (some "breakpoint") = some (some .breakpoint) := rfl

/-- **The value means a setting exactly when it is unset, empty, or the word of the set** — no other value is accepted, and none is silently read as off. -/
theorem ofVar_closed (v : Option String) :
    (ofVar v).isSome = true ↔ v = none ∨ v = some "" ∨ v = some "breakpoint" := by
  cases v with
  | none => simp [ofVar]
  | some s =>
    by_cases h : s = ""
    · subst h; simp [ofVar]
    · by_cases h2 : s = "breakpoint"
      · subst h2; simp [ofVar]
      · simp [ofVar, h, h2]

/-- **A value outside the set is a usage error**: the value yields no setting, and the caller refuses the line naming `values` (never a silent off). -/
theorem ofVar_refused (v : Option String) (h1 : v ≠ none) (h2 : v ≠ some "") (h3 : v ≠ some "breakpoint") : ofVar v = none := by
  rw [← Option.not_isSome_iff_eq_none]
  intro hs
  rcases (ofVar_closed v).1 hs with h | h | h
  · exact h1 h
  · exact h2 h
  · exact h3 h

/-- **The round trip**: the word of a setting reads back as that setting. -/
theorem ofVar_word (s : Setting) : ofVar (some s.word) = some (some s) := by cases s <;> exact ofVar_breakpoint

/-- **The word decides the setting**: two settings spelled the same word are one setting, so `--cache <word>` or `Route.cache` names one member of the set and no ambiguity. -/
theorem word_inj {s t : Setting} (h : s.word = t.word) : s = t := by cases s <;> cases t <;> simp_all [Setting.word]

/-- The legacy env-var key name (`"LUNG_CACHE"`, kept for `Route.members` compatibility; runs now read `--cache` / `Route.cache` data). -/
def var : String := "LUNG_CACHE"

/-- **The usage text of a refused value**: the one line a run prints instead of running, naming the value the set takes (never a silent off, never a default). -/
def usageSay (v : Option String) : String :=
  s!"lung-agent: --cache (the value here) is not a value this run takes: it is unset or empty for a route that needs no cache marker, or `breakpoint` (the only marker). Got: {v.getD "(unset)"}"

/-- **The verdict on the `--cache` argument, before anything is sent**: `none` when the value means a setting (unset, empty, or the word of the set), the usage text when it does not. -/
def verdict (v : Option String) : Option String := if (ofVar v).isSome then none else some (usageSay v)

/-- **A run refuses a value outside the set and nothing else**: a refusal is exactly a value that is not unset, not empty and not the word of the set. -/
theorem verdict_iff (v : Option String) :
    (verdict v).isSome = true ↔ v ≠ none ∧ v ≠ some "" ∧ v ≠ some "breakpoint" := by
  unfold verdict
  by_cases h : (ofVar v).isSome = true
  · have hnone : (if (ofVar v).isSome = true then (none : Option String) else some (usageSay v)) = none := by simp [h]
    rw [hnone]
    have hclosed : v = none ∨ v = some "" ∨ v = some "breakpoint" := (ofVar_closed v).1 h
    simp only [Option.isSome_none, Bool.false_eq_true, false_iff]
    rcases hclosed with rfl | rfl | rfl <;> simp
  · have h' : (ofVar v).isSome = false := by simpa using h
    have hne : ¬ (v = none ∨ v = some "" ∨ v = some "breakpoint") := by
      intro hh
      rw [(ofVar_closed v).2 hh] at h'
      simp at h'
    simp only [h', Bool.false_eq_true, ite_false, Option.isSome_some, true_iff]
    refine ⟨?_, ?_, ?_⟩ <;> intro hh <;> exact hne (by simp [hh])

/-- **A value of the set is never refused**, and neither is an unset or an empty one: the refusal above names the only case there is. -/
theorem verdict_ok (v : Option String) (h : v = none ∨ v = some "" ∨ v = some "breakpoint") : verdict v = none := by
  unfold verdict
  rcases h with rfl | rfl | rfl
  · rfl
  · rfl
  · rw [ofVar_breakpoint]; rfl

/-- **The setting a limits record names**: the word a run wrote (`LungSpec.RunLimits.Limits.cache`), read back as the setting `ofVar` reads it — `none` for off, and `none` for a record
this run's set does not hold (a journal from another version's run, whose word this one does not know: it marks nothing rather than guess). -/
def settingOf (recorded : Option String) : Option Setting := (ofVar recorded).bind id

theorem settingOf_none : settingOf none = none := rfl

theorem settingOf_breakpoint : settingOf (some "breakpoint") = some .breakpoint := rfl

/-- **A run's settings, as the limits record them**: the setting in force, `none` off (`LungSpec.RunLimits.Limits.cache`). Its own word, so a journal says what the run did. -/
def record (s : Option Setting) : Option String := s.map Setting.word

theorem record_off : record none = none := rfl

theorem record_breakpoint : record (some .breakpoint) = some "breakpoint" := rfl

/-- A route as the registry may name it (the class entry's `cache` value, `Lung.Models.Route.cache`): the setting its agent runs under, or nothing (no marker is requested). -/
inductive Route where
  /-- The class entry names this setting: `Route.cache` / `--cache` carries `<word>`. -/
  | of (s : Setting)
  /-- The class entry names no marker, or spells `none`: no cache marker is requested. -/
  | none
  deriving Repr, DecidableEq

/-- **The route a registry class's `cache` value names**: absent, empty or `none` changes nothing; a word of the set is that setting; any other word is a configuration error (nothing is
appended), never a guess at the nearest setting. -/
def Route.ofValue (v : Option String) : Option Route :=
  match v with
  | Option.none => some Route.none
  | Option.some s =>
    if s = "" then some Route.none
    else if s = "none" then some Route.none
    else if s = "breakpoint" then some (Route.of .breakpoint)
    else Option.none

theorem route_absent : Route.ofValue none = some Route.none := by simp [Route.ofValue]
theorem route_none_word : Route.ofValue (some "none") = some Route.none := by simp [Route.ofValue]
theorem route_empty_word : Route.ofValue (some "") = some Route.none := by simp [Route.ofValue]

/-- **A class entry that names a word outside the set appends nothing** (a configuration error the caller reports, never a guess). -/
theorem route_other : Route.ofValue (some "on") = Option.none := by decide
theorem route_breakpoint : Route.ofValue (some "breakpoint") = some (Route.of .breakpoint) := by simp [Route.ofValue]

/-- **Legacy key-value pairs for a route's cache setting**: `[(var, s.word)]` for a class entry that names a setting, and `[]` otherwise (kept for spec compatibility; `WorkEnv.no_cache_env` proves `LUNG_CACHE` is never emitted in `agentEnv`, and `Route.cache` / `--cache` carries the setting directly). -/
def Route.members : Route → List (String × String)
  | Route.of s => [(var, s.word)]
  | Route.none => []

/-- **A class without the key, or with `none`, has no members.** -/
theorem members_none : Route.members Route.none = [] := rfl

/-- **A class that names the setting pairs it with `var`.** -/
theorem members_breakpoint : Route.members (Route.of .breakpoint) = [(var, "breakpoint")] := rfl

/-- **What a route carries, `ofVar` reads**: the value a class names is the word its setting has, which `ofVar` reads back as that setting (`ofVar_word`). So the marker
a class asks for via `Route.cache` / `--cache` is the marker the requests carry, and a class with no key leaves the setting unset. -/
theorem route_exports (s : Setting) (v : String) (h : (var, v) ∈ Route.members (Route.of s)) : ofVar (some v) = some (some s) := by
  simp only [Route.members, List.mem_singleton, Prod.mk.injEq] at h
  obtain ⟨-, rfl⟩ := h
  exact ofVar_word s

/-! ## The history and the tail -/

/-- The closing message of a request and the ephemeral notice the handler pushes after it: the **tail**, which the marker never names. A tail is opaque here: nothing of its text is read. -/
structure Tail (α : Type) where
  /-- The request's closing message (`LungSpec.ModelPlan.closingK`'s), when there is one. -/
  closing : Option α := none
  /-- An ephemeral notice the handler pushes after the closing message, when there is one. -/
  notice  : Option α := none
  deriving Repr

/-- The tail's messages, in the order the handler pushes them: the closing message, then the notice. -/
def Tail.msgs {α : Type} (t : Tail α) : List α :=
  (match t.closing with | some c => [c] | none => []) ++ (match t.notice with | some n => [n] | none => [])

/-- **The history of a request**: the system text and the rendered context — the messages `LungSpec.ModelPlan.requestMsgs` builds, and nothing of the tail. -/
def history {α : Type} (sys : α) (rendered : List α) : List α := [sys] ++ rendered

/-- **What the provider is shown**: the history, then the tail (`Lung.Interp.callModel`'s `msgs`: `requestMsgs` with the closing message, then the notice pushed after it). -/
def fullMsgs {α : Type} (sys : α) (rendered : List α) (t : Tail α) : List α := history sys rendered ++ t.msgs

/-- **The request's messages are the history followed by the tail**: nothing above the history, nothing before the tail. -/
theorem fullMsgs_append {α : Type} (sys : α) (rendered : List α) (t : Tail α) :
    fullMsgs sys rendered t = history sys rendered ++ t.msgs := rfl

/-- **The history is a prefix of the request** (`List.IsPrefix`): the request's messages begin with the history's, in order, and the tail is what follows. That the tail's messages
therefore sit at indices at or past the history's length is `msgAt_history_eq`'s converse, used where it is needed (`no_tail_marked` needs only the forward direction). -/
theorem tail_after_history {α : Type} (sys : α) (rendered : List α) (t : Tail α) : history sys rendered <+: fullMsgs sys rendered t :=
  ⟨t.msgs, rfl⟩

/-- The message at an index of a list, when there is one (`List.getElem?`; `at` is a reserved word of Lean's own grammar). A `def`, so that the theorems about it (`msgAt_map`,
`msgAt_history_eq`) can be stated about the same function the handler's `Array`→`List` reading has. -/
def msgAt {α : Type} (l : List α) (i : Nat) : Option α := l[i]?

/-- **A message at an index of the history is the message at that index of the request**: the tail changes no earlier index (`List.getElem?_append_left`). -/
theorem msgAt_history_eq {α : Type} (sys : α) (rendered : List α) (t : Tail α) (i : Nat)
    (hi : i < (history sys rendered).length) : msgAt (fullMsgs sys rendered t) i = msgAt (history sys rendered) i := by
  unfold msgAt fullMsgs
  rw [List.getElem?_append_left hi]

/-! ## The index of the marked message -/

/-- **The index of the last message of the history that can carry the cache marker**: the pinned library's `lastMarkable` over the library's own encoding of each message. `none` for an
empty history, or one whose messages are assistant turns of calls only. -/
def markIndex (hist : List Stored.Msg) : Option Nat := lastMarkable (hist.map message)

/-- **An empty history marks nothing.** -/
theorem markIndex_nil : markIndex [] = none := rfl

/-- The message at an index of a mapped list is the map of the message at that index of the list. -/
theorem msgAt_map {α β : Type} (f : α → β) (l : List α) (i : Nat) : msgAt (l.map f) i = (msgAt l i).map f := by
  simp [msgAt]

/-- A member of a mapped list is the map of a member of it. -/
theorem mem_map_of_mem' {α β : Type} (f : α → β) (l : List α) (m : α) (h : m ∈ l) : f m ∈ l.map f :=
  List.mem_map_of_mem h

/-! ### The library's `lastMarkable`, restated: it names the LAST message that can carry a marker -/

/-- `lastMarkable`, one message at a time: the tail's index (one further), else the head's `0` when the head can carry a marker. -/
theorem lastMarkable_cons (m : RequestMessage) (ms : List RequestMessage) :
    lastMarkable (m :: ms) = (match lastMarkable ms with | some j => some (j + 1) | none => match markable m with | true => some 0 | false => none) := rfl

/-- When `lastMarkable` is `none`, no message of the list can carry a marker. -/
theorem lastMarkable_none_spec : ∀ (ms : List RequestMessage), lastMarkable ms = none → ∀ m ∈ ms, markable m = false
  | [], _, m, hm => by simp at hm
  | m :: ms, h, m', hm' => by
    rw [lastMarkable_cons] at h
    cases hl : lastMarkable ms with
    | some i => rw [hl] at h; simp at h
    | none =>
      rw [hl] at h
      cases hm : markable m with
      | true => rw [hm] at h; simp at h
      | false =>
        rcases List.mem_cons.1 hm' with rfl | hmem
        · exact hm
        · exact lastMarkable_none_spec ms hl m' hmem

/-- When `lastMarkable` is `some j`, the message at `j` can carry a marker and no later one can. -/
theorem lastMarkable_some_spec : ∀ (ms : List RequestMessage) (j : Nat), lastMarkable ms = some j →
    ∃ m, ms[j]? = some m ∧ markable m = true ∧ ∀ k, j < k → ∀ m', ms[k]? = some m' → markable m' = false
  | [], j, h => by simp [lastMarkable] at h
  | m :: ms, j, h => by
    rw [lastMarkable_cons] at h
    cases hl : lastMarkable ms with
    | some i =>
      rw [hl] at h
      simp only [Option.some.injEq] at h
      subst h
      obtain ⟨m', hm', hmk, hlater⟩ := lastMarkable_some_spec ms i hl
      refine ⟨m', ?_, hmk, ?_⟩
      · rw [List.getElem?_cons_succ]; exact hm'
      · intro k hk m'' hm''
        cases k with
        | zero => omega
        | succ k' =>
          rw [List.getElem?_cons_succ] at hm''
          exact hlater k' (by omega) m'' hm''
    | none =>
      rw [hl] at h
      cases hm : markable m with
      | true =>
        simp only [hm] at h
        simp only [Option.some.injEq] at h
        subst h
        refine ⟨m, ?_, hm, ?_⟩
        · rw [List.getElem?_cons_zero]
        · intro k hk m' hm'
          cases k with
          | zero => omega
          | succ k' =>
            rw [List.getElem?_cons_succ] at hm'
            exact lastMarkable_none_spec ms hl m' (List.mem_of_getElem? hm')
      | false => rw [hm] at h; simp at h

/-- **`lastMarkable` answers what a caller needs**: the message at the index it gives can carry a marker, no later one can, and it is `none` exactly when no message can. -/
theorem lastMarkable_spec (ms : List RequestMessage) :
    (match lastMarkable ms with
     | some j => ∃ m, ms[j]? = some m ∧ markable m = true ∧ ∀ k, j < k → ∀ m', ms[k]? = some m' → markable m' = false
     | none => ∀ m ∈ ms, markable m = false) := by
  cases hl : lastMarkable ms with
  | some j => exact lastMarkable_some_spec ms j hl
  | none => exact lastMarkable_none_spec ms hl

/-- The index `lastMarkable` gives names a message of the list that can carry a marker. -/
theorem lastMarkable_some_markable (ms : List RequestMessage) (j : Nat) (h : lastMarkable ms = some j) :
    ∃ m, ms[j]? = some m ∧ markable m = true := by
  obtain ⟨m, hm, hmk, _⟩ := lastMarkable_some_spec ms j h
  exact ⟨m, hm, hmk⟩

/-- After the index `lastMarkable` gives, no message can carry a marker. -/
theorem lastMarkable_no_later (ms : List RequestMessage) (j k : Nat) (h : lastMarkable ms = some j) (hk : j < k) :
    ∀ m, ms[k]? = some m → markable m = false := by
  obtain ⟨_, _, _, hlater⟩ := lastMarkable_some_spec ms j h
  exact hlater k hk

/-- **`lastMarkable` is `none` exactly when no message of the list can carry a marker.** -/
theorem lastMarkable_none_iff (ms : List RequestMessage) : lastMarkable ms = none ↔ ∀ m ∈ ms, markable m = false := by
  constructor
  · exact lastMarkable_none_spec ms
  · intro h
    cases hl : lastMarkable ms with
    | none => rfl
    | some j =>
      obtain ⟨m, hm, hmk⟩ := lastMarkable_some_markable ms j hl
      rw [h m (List.mem_of_getElem? hm)] at hmk
      exact absurd hmk (by simp)

/-- `lastMarkable` of the empty list is `none`. -/
theorem lastMarkable_nil : lastMarkable ([] : List RequestMessage) = none := rfl

/-! ### The index, for a history -/

/-- **`markIndex` is the last markable message of the history** — the message at the index it gives can carry a marker, no later one of the history can, and `none` says no message can. -/
theorem markIndex_spec (hist : List Stored.Msg) :
    (match markIndex hist with
     | some i => ∃ m, msgAt hist i = some m ∧ markable (message m) = true ∧
                     ∀ k, i < k → ∀ m', msgAt hist k = some m' → markable (message m') = false
     | none => ∀ m ∈ hist, markable (message m) = false) := by
  unfold markIndex
  cases hl : lastMarkable (hist.map message) with
  | some j =>
    obtain ⟨m, hm, hmk, hlater⟩ := lastMarkable_some_spec _ j hl
    have hm' : (msgAt hist j).map message = some m := by rw [← msgAt_map]; exact hm
    obtain ⟨m0, hm0, rfl⟩ := Option.map_eq_some_iff.1 hm'
    refine ⟨m0, hm0, hmk, ?_⟩
    intro k hk m' hm'
    exact hlater k hk (message m') (by simpa [msgAt] using congrArg (Option.map message) hm')
  | none =>
    intro m hm
    exact lastMarkable_none_spec _ hl _ (mem_map_of_mem' message hist m hm)

/-- **`markIndex` names a message of the history, and it can carry a marker.** -/
theorem markIndex_some_markable (hist : List Stored.Msg) (i : Nat) (h : markIndex hist = some i) :
    ∃ m, msgAt hist i = some m ∧ markable (message m) = true := by
  unfold markIndex at h
  obtain ⟨m, hm, hmk⟩ := lastMarkable_some_markable _ i h
  have hm' : (msgAt hist i).map message = some m := by rw [← msgAt_map]; exact hm
  obtain ⟨m0, hm0, rfl⟩ := Option.map_eq_some_iff.1 hm'
  exact ⟨m0, hm0, hmk⟩

/-- **No message of the history past the index can carry a marker.** -/
theorem markIndex_no_later (hist : List Stored.Msg) (i k : Nat) (h : markIndex hist = some i) (hk : i < k) :
    ∀ m, msgAt hist k = some m → markable (message m) = false := by
  unfold markIndex at h
  intro m hm
  exact lastMarkable_no_later _ i k h hk (message m) (by simpa [msgAt] using congrArg (Option.map message) hm)

/-- **`markIndex` is `none` exactly when no message of the history can carry a marker** (the empty history, or one whose messages are assistant turns of calls only). -/
theorem markIndex_none_iff (hist : List Stored.Msg) :
    markIndex hist = none ↔ ∀ m ∈ hist, markable (message m) = false := by
  unfold markIndex
  rw [lastMarkable_none_iff]
  constructor
  · intro h m hm; exact h _ (mem_map_of_mem' message hist m hm)
  · intro h m hm
    obtain ⟨m0, hm0, rfl⟩ := List.mem_map.1 hm
    exact h m0 hm0

/-- **The index is inside the history**: `some i` names a message the history holds, so `i` is below its length. -/
theorem markIndex_lt_length (hist : List Stored.Msg) (i : Nat) (h : markIndex hist = some i) : i < hist.length := by
  obtain ⟨m, hm, -⟩ := markIndex_some_markable hist i h
  exact (List.getElem?_eq_some_iff.1 hm).1

/-- **The marked message is a message of the history**: the shaping never reaches a message the history does not hold. It needs the message's own index in the history and nothing
else (the marker request `_hi` is a parameter so a caller can pass the `markIndex` it computed without unfolding it). -/
theorem marked_is_history (hist : List Stored.Msg) (i : Nat) (m : Stored.Msg) (_hi : markIndex hist = some i) (hm : msgAt hist i = some m) :
    m ∈ hist :=
  List.mem_of_getElem? hm

/-- **No message of the tail is ever marked**: the request's messages are the history followed by the tail, the index is inside the history, so the message at that index of the whole
request is the history's own (`msgAt_history_eq`) — whichever tail the handler appends (a closing message, an ephemeral notice, both, or neither). -/
theorem no_tail_marked (sys : Stored.Msg) (rendered hist : List Stored.Msg) (t : Tail Stored.Msg) (i : Nat)
    (hh : hist = history sys rendered) (hi : markIndex hist = some i) :
    i < (history sys rendered).length ∧ msgAt (fullMsgs sys rendered t) i = msgAt hist i := by
  subst hh
  have hlt := markIndex_lt_length _ i hi
  exact ⟨hlt, msgAt_history_eq sys rendered t i hlt⟩

/-! ## Off is today's request -/

/-- The index a request carries, for the setting in force: none when the setting is off (today's request), the history's `markIndex` when it is on. -/
def cacheAt (s : Option Setting) (hist : List Stored.Msg) : Option Nat :=
  match s with
  | none => none
  | some .breakpoint => markIndex hist

/-- **Off, no marker request is made.** -/
theorem cacheAt_off (hist : List Stored.Msg) : cacheAt none hist = none := rfl

/-- **On, the marker request is the index of the history's last markable message.** -/
theorem cacheAt_on (hist : List Stored.Msg) : cacheAt (some .breakpoint) hist = markIndex hist := rfl

/-! ### The library's plain encoding, restated: no marker request is the plain request -/

/-- A list of messages written with no marker request is the plain encoding of each, in order. -/
theorem encodeMessagesFrom_none : ∀ (ms : List RequestMessage), encodeMessagesFrom none ms = ms.map encodeMessage
  | [] => rfl
  | m :: ms => by
    show encodeMessage m :: encodeMessagesFrom none ms = encodeMessage m :: List.map encodeMessage ms
    rw [encodeMessagesFrom_none ms]

/-- **A request encoded with no marker request is the plain encoding**: the marker is the encoder's one extra argument, and it changes nothing when it is absent. -/
theorem encodeWith_none (r : Request) : r.encodeWith none = r.encode := by
  unfold Request.encodeWith Request.encode
  rw [encodeMessagesFrom_none]

/-- **Off, the encoded request is today's, byte for byte** (the form a run reads: the index `cacheAt` computes). -/
theorem encode_off (r : Request) (hist : List Stored.Msg) : r.encodeWith (cacheAt none hist) = r.encode := by
  rw [cacheAt_off, encodeWith_none]

/-! ## The shape: one marked message, with the same text -/

/-- The `content` of a written message (the library's `get`: an absent key reads as `null`). -/
def content (v : Value) : Value := VbmLlm.get v "content"

/-- **A plain message of a text carries it as a string.** -/
theorem plain_content (m : RequestMessage) (t : String) (ht : msgText m = some t) :
    content (encodeMessage m) = Value.str t := by
  unfold content
  cases m with
  | system c => simp [msgText] at ht; subst ht; simp [encodeMessage, VbmLlm.get, VbmLlm.lookup, VbmLlm.go]
  | developer c => simp [msgText] at ht; subst ht; simp [encodeMessage, VbmLlm.get, VbmLlm.lookup, VbmLlm.go]
  | user c => simp [msgText] at ht; subst ht; simp [encodeMessage, VbmLlm.get, VbmLlm.lookup, VbmLlm.go]
  | userParts _ => simp [msgText] at ht
  | assistant c cs =>
    simp only [msgText] at ht
    cases c with
    | none => simp at ht
    | some c =>
      simp only [Option.some.injEq] at ht
      subst ht
      cases cs with
      | nil => simp [encodeMessage, opt, VbmLlm.get, VbmLlm.lookup, VbmLlm.go]
      | cons x xs => simp [encodeMessage, orNullStr, VbmLlm.get, VbmLlm.lookup, VbmLlm.go]
  | tool i c => simp [msgText] at ht; subst ht; simp [encodeMessage, VbmLlm.get, VbmLlm.lookup, VbmLlm.go]

/-- **A marked message's content is the one-part array of its text** — `{"type":"text","text":<the text>,"cache_control":{"type":"ephemeral"}}`, whose text is unchanged
(`markedContent`, `markedText?`). -/
theorem marked_content (m : RequestMessage) (t : String) (ht : msgText m = some t) :
    content (encodeMessageMarked m) = markedContent t ∧ markedText? (content (encodeMessageMarked m)) = some t := by
  have hc : content (encodeMessageMarked m) = markedContent t := by
    unfold content
    cases m with
    | system c => simp [msgText] at ht; subst ht; simp [encodeMessageMarked, VbmLlm.get, VbmLlm.lookup, VbmLlm.go]
    | developer c => simp [msgText] at ht; subst ht; simp [encodeMessageMarked, VbmLlm.get, VbmLlm.lookup, VbmLlm.go]
    | user c => simp [msgText] at ht; subst ht; simp [encodeMessageMarked, VbmLlm.get, VbmLlm.lookup, VbmLlm.go]
    | userParts _ => simp [msgText] at ht
    | assistant c cs =>
      simp only [msgText] at ht
      cases c with
      | none => simp at ht
      | some c =>
        simp only [Option.some.injEq] at ht
        subst ht
        cases cs <;> simp [encodeMessageMarked, VbmLlm.get, VbmLlm.lookup, VbmLlm.go]
    | tool i c => simp [msgText] at ht; subst ht; simp [encodeMessageMarked, VbmLlm.get, VbmLlm.lookup, VbmLlm.go]
  refine ⟨hc, ?_⟩
  rw [hc]
  simp [markedContent, cacheControl, markedText?, VbmLlm.get, VbmLlm.lookup, VbmLlm.go]

/-- **A message can carry a marker exactly when it has text** (the library's `markable` reads `msgText`). -/
theorem markable_iff (m : RequestMessage) :
    markable m = true ↔ (∃ t, msgText m = some t) ∨ (∃ ps, m = .userParts ps ∧ ps.any ContentPart.isText = true) := by
  cases m with
  | userParts ps => simp [markable, msgText]
  | system c => simp [markable, msgText]
  | developer c => simp [markable, msgText]
  | user c => simp [markable, msgText]
  | assistant c cs =>
    cases c <;> simp [markable, msgText]
  | tool i c => simp [markable, msgText]

/-- A message that can carry a marker is written with it; a message that cannot is written plainly (the library's `encodeMessageAt`). -/
theorem messageAt_marked (m : RequestMessage) (h : markable m = true) : encodeMessageAt m = encodeMessageMarked m :=
  ite_eq_left h

theorem messageAt_plain (m : RequestMessage) (h : markable m = false) : encodeMessageAt m = encodeMessage m :=
  ite_eq_right (by simpa using h)

/-- The messages written with a marker request at `i` are the plain ones with position `i` written by `encodeMessageAt`: one message changes its shape, in its own place, and no message is
added, dropped or reordered. -/
theorem encodeMessagesFrom_lt : ∀ (i : Nat) (ms : List RequestMessage) (m : RequestMessage), ms[i]? = some m →
    encodeMessagesFrom (some i) ms = (ms.map encodeMessage).set i (encodeMessageAt m)
  | 0, [], m, h => by simp at h
  | 0, x :: xs, m, h => by
    rw [List.getElem?_cons_zero] at h
    cases h
    show encodeMessageAt x :: encodeMessagesFrom none xs = (encodeMessage x :: List.map encodeMessage xs).set 0 (encodeMessageAt x)
    rw [List.set_cons_zero, encodeMessagesFrom_none]
  | i + 1, [], m, h => by simp at h
  | i + 1, x :: xs, m, h => by
    rw [List.getElem?_cons_succ] at h
    simp only [encodeMessagesFrom, List.map_cons, List.set_cons_succ]
    rw [encodeMessagesFrom_lt i xs m h]

/-- **No message's text changes with the marker.** The messages a request carries with the marker at `i` are the plain ones with position `i` written by `encodeMessageAt`, and that one
message's content is the one-part array of the very text its plain content carried (`marked_content`, `plain_content`); every other message is written exactly as before. So the prompt
the provider reads is the same text, in the same order and the same number of messages, with and without the marker (decision 0002's byte-for-byte extension holds for the content). -/
theorem no_text_changes (hist : List Stored.Msg) (i : Nat) (m : Stored.Msg) (hm : msgAt hist i = some m) :
    encodeMessagesFrom (some i) (hist.map message) =
        (hist.map (fun m => encodeMessage (message m))).set i (encodeMessageAt (message m)) ∧
      (∀ t, msgText (message m) = some t →
        (markable (message m) = true → content (encodeMessageAt (message m)) = markedContent t ∧ markedText? (content (encodeMessageAt (message m))) = some t) ∧
        (markable (message m) = false → content (encodeMessageAt (message m)) = content (encodeMessage (message m)))) := by
  have hmap : (hist.map message)[i]? = some (message m) := by simpa [msgAt] using congrArg (Option.map message) hm
  refine ⟨?_, ?_⟩
  · rw [encodeMessagesFrom_lt i _ _ hmap, List.map_map]
    rfl
  · intro t ht
    refine ⟨fun hk => ?_, fun hk => ?_⟩
    · rw [messageAt_marked _ hk]
      exact marked_content _ t ht
    · rw [messageAt_plain _ hk]

/-! ## The marker moves between two requests of one run -/

/-- **The second request's marked message, when its index is at or past the prefix, is one of the new messages**, and it can carry a marker. -/
theorem index_is_new (hist extra : List Stored.Msg) (j : Nat) (h : markIndex (hist ++ extra) = some j)
    (hj : hist.length ≤ j) :
    ∃ m, msgAt extra (j - hist.length) = some m ∧ markable (message m) = true := by
  obtain ⟨m, hm, hmk⟩ := markIndex_some_markable (hist ++ extra) j h
  rw [show msgAt (hist ++ extra) j = msgAt extra (j - hist.length) from by unfold msgAt; rw [List.getElem?_append_right hj]] at hm
  exact ⟨m, hm, hmk⟩

/-- **The marker MOVES**: where the second request's history is the first's followed by the new messages, and the second request's marker request is at or past the prefix, the two
indices differ — the message the first request marked is not the one the second request marks — and the second request's marked message is one of the new messages, so it can carry a
marker. The hypothesis is not automatic: it holds exactly when some new message can carry a marker (`index_is_new` needs it as well), and a run whose appended message cannot (an
assistant turn of tool calls only) keeps the marker where it was — the prefix it ends is still the cacheable one. -/
theorem marker_moves (hist extra : List Stored.Msg) (i j : Nat) (hi : markIndex hist = some i)
    (hj : markIndex (hist ++ extra) = some j) (hnew : hist.length ≤ j) :
    i ≠ j ∧ i < hist.length ∧ hist.length ≤ j ∧
      ∃ m, msgAt extra (j - hist.length) = some m ∧ markable (message m) = true := by
  have hlt := markIndex_lt_length hist i hi
  exact ⟨by omega, hlt, hnew, index_is_new hist extra j hj hnew⟩

/-! ## The witnesses: each conditional statement, applied to a hand-built history -/

/-- The system message of a request. -/
def sys : Stored.Msg := .text "system" "sys"

/-- A user message. -/
def usr : Stored.Msg := .text "user" "hi"

/-- An assistant turn of tool calls only: it has no content part, so no marker can go on it (`markable_cases`). -/
def asst : Stored.Msg := .asst "" #[]

/-- A tool result: text, so it can carry a marker. -/
def tool : Stored.Msg := .tool "c1" "r"

/-- **The library's view of the hand-built messages**: which of them can carry a marker. -/
theorem markable_cases :
    markable (message sys) = true ∧ markable (message usr) = true ∧ markable (message asst) = false ∧ markable (message tool) = true :=
  ⟨rfl, rfl, rfl, rfl⟩

/-- **`markIndex` on hand-built histories**: the last message that can carry a marker, past the assistant calls after it; none for an empty history and for one of assistant calls only. -/
theorem markIndex_cases :
    markIndex ([sys, usr, asst] : List Stored.Msg) = some 1 ∧
    markIndex ([asst, tool] : List Stored.Msg) = some 1 ∧
    markIndex ([asst] : List Stored.Msg) = none ∧
    markIndex ([] : List Stored.Msg) = none ∧
    markIndex ([sys] : List Stored.Msg) = some 0 :=
  ⟨rfl, rfl, rfl, rfl, rfl⟩

/-- **`markIndex_none_iff`'s hypothesis can hold**: a history of assistant turns of calls only has no markable message, and `markIndex` says so. -/
theorem markIndex_none_witness : (∀ m ∈ ([asst] : List Stored.Msg), markable (message m) = false) ∧ markIndex [asst] = none :=
  ⟨by intro m hm; rw [List.mem_singleton] at hm; subst hm; rfl, rfl⟩

/-- **`markIndex_spec`'s hypothesis can hold**: `[sys, usr, asst]` marks `1`, the user message, and the assistant turn after it cannot carry a marker. -/
theorem markIndex_spec_witness :
    (∃ m, msgAt ([sys, usr, asst] : List Stored.Msg) 1 = some m ∧ markable (message m) = true) ∧
    (∀ m, msgAt ([sys, usr, asst] : List Stored.Msg) 2 = some m → markable (message m) = false) :=
  ⟨⟨usr, rfl, rfl⟩, by
    intro m hm
    rw [show msgAt ([sys, usr, asst] : List Stored.Msg) 2 = some asst from rfl] at hm
    cases hm
    rfl⟩

/-- **`marker_moves`'s hypothesis can hold**: the history `[sys, usr]` marks `1`; extended by the tool result it marks `2`, which is its new last message, at or past the prefix's length
(2). And the other case the hypothesis does NOT hold in, so the statement is not read as a claim it does not make: extended by an assistant turn of tool calls only, the marker stays
on `1` (`markIndex [sys, usr, asst] = some 1`). -/
theorem marker_moves_witness :
    markIndex ([sys, usr] : List Stored.Msg) = some 1 ∧
    markIndex (([sys, usr] : List Stored.Msg) ++ [tool]) = some 2 ∧
    ([sys, usr] : List Stored.Msg).length ≤ 2 ∧
    (1 : Nat) ≠ 2 ∧ ([sys, usr] : List Stored.Msg).length ≤ 2 ∧
    (∃ m, msgAt [tool] (2 - ([sys, usr] : List Stored.Msg).length) = some m ∧ markable (message m) = true) ∧
    markIndex ([sys, usr] ++ [asst] : List Stored.Msg) = some 1 := by
  refine ⟨rfl, rfl, by decide, by decide, by decide, ?_, rfl⟩
  obtain ⟨-, -, -, h⟩ := marker_moves [sys, usr] [tool] 1 2 rfl rfl (by decide)
  exact h

/-- **`no_text_changes`'s hypothesis can hold, and its content**: the user message at index `1` carries the text `hi` as a string without the marker and as the one-part array with it,
reading back as `hi` both ways. -/
theorem no_text_changes_witness :
    content (encodeMessageAt (message usr)) = markedContent "hi" ∧
    markedText? (content (encodeMessageAt (message usr))) = some "hi" ∧
    content (encodeMessage (message usr)) = Value.str "hi" := by
  have h := (no_text_changes [sys, usr] 1 usr rfl).2 "hi" rfl
  exact ⟨(h.1 rfl).1, (h.1 rfl).2, plain_content _ "hi" rfl⟩

/-- **`no_text_changes`'s structure, applied**: the messages of `[sys, usr]` with the marker at `1` are the plain ones with position `1` written by `encodeMessageAt`. -/
theorem no_text_changes_structure :
    encodeMessagesFrom (some 1) (([sys, usr] : List Stored.Msg).map message) =
      (([sys, usr] : List Stored.Msg).map (fun m => encodeMessage (message m))).set 1 (encodeMessageAt (message usr)) :=
  (no_text_changes [sys, usr] 1 usr rfl).1

/-- **`no_tail_marked`'s hypothesis can hold, and what it says**: a request whose history is `[sys, usr]` (marked at `1`) with a closing message and an ephemeral notice after it — the
index is still inside the history, the message at it is the history's, and neither message of the tail (`2`, `3`) is the one the index names. -/
theorem no_tail_marked_witness :
    (markIndex ([sys, usr] : List Stored.Msg) = some 1) ∧
    (1 < (history sys [usr]).length) ∧
    (msgAt (fullMsgs sys [usr] ⟨some asst, some tool⟩) 1 = msgAt ([sys, usr] : List Stored.Msg) 1) ∧
    (msgAt (fullMsgs sys [usr] ⟨some asst, some tool⟩) 1 ≠ msgAt (fullMsgs sys [usr] ⟨some asst, some tool⟩) 2) ∧
    (msgAt (fullMsgs sys [usr] ⟨some asst, some tool⟩) 1 ≠ msgAt (fullMsgs sys [usr] ⟨some asst, some tool⟩) 3) := by
  refine ⟨rfl, by decide, ?_, by decide, by decide⟩
  exact (no_tail_marked sys [usr] [sys, usr] ⟨some asst, some tool⟩ 1 rfl rfl).2

/-- A request of one user message, for the concrete cases (the others of its fields at their default). -/
def theRequest : Request := { model := "m", messages := [message usr] }

/-- **`encode_off`'s statement, applied**: an encoded request with the setting off is the plain encoding. -/
theorem encode_off_witness : theRequest.encodeWith (cacheAt none [usr]) = theRequest.encode :=
  encode_off _ _

/-- **The marked message carries its text in the one-part marked array, and an unmarked neighbour carries a plain string**: applied to `[sys, usr]`, whose markIndex is `1` (the user
message is the marked one; the system message is not, and is written as the plain string it was). -/
theorem marker_shape_witness :
    (markedText? (content (encodeMessageAt (message usr))) = some "hi") ∧
    (content (encodeMessage (message sys)) = Value.str "sys") := by
  refine ⟨(no_text_changes_witness).2.1, plain_content _ "sys" rfl⟩

/-- **A marked request differs from the plain one**: the marker is not a no-op (`markedContent` is not a plain string). -/
theorem marked_not_plain : markedContent "hi" ≠ Value.str "hi" := by
  simp [markedContent]

/-- **The switch's set is closed, applied**: `none`, `""` and `breakpoint` are read, and `on` is refused (a usage error), never read as off. -/
theorem ofVar_witness : ofVar none = some none ∧ ofVar (some "") = some none ∧ ofVar (some "breakpoint") = some (some .breakpoint) ∧ ofVar (some "on") = none :=
  ⟨ofVar_unset, ofVar_empty, ofVar_breakpoint, by simp [ofVar]⟩

/-- **A registry class with `cache` maps to its setting, and one without maps to `Route.none`**, applied. -/
theorem route_witness :
    Route.ofValue (some "breakpoint") = some (Route.of .breakpoint) ∧ Route.members (Route.of .breakpoint) = [(var, "breakpoint")] ∧
    Route.ofValue none = some Route.none ∧ Route.members Route.none = [] ∧ Route.ofValue (some "on") = Option.none :=
  ⟨route_breakpoint, rfl, route_absent, rfl, route_other⟩


/-- **Non-vacuity witnesses for `verdict_ok`, `verdict_iff`, and `word_inj`**: valid settings yield `none`, invalid values yield `some`, and `Setting.word` is injective. -/
example : verdict none = none := verdict_ok none (Or.inl rfl)
example : verdict (some "") = none := verdict_ok (some "") (Or.inr (Or.inl rfl))
example : verdict (some "breakpoint") = none := verdict_ok (some "breakpoint") (Or.inr (Or.inr rfl))
example : (verdict (some "on")).isSome = true := (verdict_iff (some "on")).2 (by decide)
example : Setting.breakpoint.word = Setting.breakpoint.word → Setting.breakpoint = Setting.breakpoint := word_inj

/-- **Non-vacuity witness for `route_exports`**. -/
example : ofVar (some "breakpoint") = some (some .breakpoint) :=
  route_exports .breakpoint "breakpoint" (by simp [Route.members, Setting.word])

/-- **Non-vacuity witnesses for `lastMarkable_*`**: `lastMarkable` finds index `1` on `[message sys, message usr, message asst]`, `none` on `[message asst]`, and no later message is markable. -/
example : ∃ m, [message sys, message usr, message asst][1]? = some m ∧ markable m = true :=
  lastMarkable_some_markable [message sys, message usr, message asst] 1 rfl
example : ∀ m, [message sys, message usr, message asst][2]? = some m → markable m = false :=
  lastMarkable_no_later [message sys, message usr, message asst] 1 2 rfl (by decide)
example : ∀ m ∈ [message asst], markable m = false :=
  lastMarkable_none_spec [message asst] rfl

/-- **Non-vacuity witnesses for `markIndex_lt_length` and `marked_is_history`**. -/
example : 1 < ([sys, usr, asst] : List Stored.Msg).length :=
  markIndex_lt_length [sys, usr, asst] 1 rfl
example : usr ∈ ([sys, usr, asst] : List Stored.Msg) :=
  marked_is_history [sys, usr, asst] 1 usr rfl rfl

/-- **Non-vacuity witnesses for `messageAt_marked` and `messageAt_plain`**. -/
example : encodeMessageAt (message usr) = encodeMessageMarked (message usr) :=
  messageAt_marked (message usr) rfl
example : encodeMessageAt (message asst) = encodeMessage (message asst) :=
  messageAt_plain (message asst) rfl

/-- **Non-vacuity witness for `marked_content`**. -/
example : content (encodeMessageMarked (message usr)) = markedContent "hi" ∧
    markedText? (content (encodeMessageMarked (message usr))) = some "hi" :=
  marked_content (message usr) "hi" rfl

end LungSpec.CacheMark
