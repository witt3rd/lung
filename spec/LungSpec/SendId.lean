import LungSpec.SendTool
/-! # LungSpec.SendId: the id of the item `send` puts on the queue (mesh step 5a, decision 0029)

STATUS: unwired (nothing imports it; no `impl/` binds it yet). The `send` tool's wiring (step 5b) takes its id from here.

`lung.send` is idempotent per id: the queue refuses a second send of an id (`lung-q send` exit 10: "an id is sent once, ever"). So the id decides whether a replayed model call double-sends. `SendTool` says only
that the id `send` answers is the queue's; this module says what the id IS: a function of the sending instance and of the tool call's own id, the shape `agent:<sender>/<cid>` of decision 0016 (the sender
of an item; `cid` the correlation id, stable across retries). The tool call's id is the model provider's, written once per call and the same in a replay of that call.

* `mintId sender cid`: `agent:` ++ sender ++ `/` ++ cid.
* `mint sender cid`: the id, or a typed `Refusal`: `emptySender`, `slashInSender` (the `/` is what ends the sender, so a sender holding one would make two calls collide), `emptyCid`.

Proved, each beside a non-vacuity witness: `mintId_congr` (equal calls give equal ids: a replay is the same id), `mintId_injective` (calls that differ in the sender or in the call id give different ids, for every
sender without a `/`), `mint_ok_iff` (an id is minted exactly for a non-empty sender without `/` and a non-empty call id, and then it is `mintId`), `mintId_prefix` (every id is `agent:` and a rest, so it names a send by an instance) and `mint_injective` (the same through the refusing function).

Not proved: that the queue refuses the repeat (the pool's conformance suite), that the provider's call id is the same in a replay, that the queue accepts every character of the id. -/
namespace LungSpec.SendId

/-- Why a call has no id. -/
inductive Refusal where
  /-- The sending instance's name is empty. -/
  | emptySender
  /-- The sending instance's name holds a `/`, which would end it early. -/
  | slashInSender
  /-- The tool call's own id is empty. -/
  | emptyCid
  deriving DecidableEq, Repr

/-- The prefix of every id `send` mints. -/
def prefixOf : String := "agent:"

/-- **The id**: `agent:<sender>/<cid>`. -/
def mintId (sender cid : String) : String := prefixOf ++ sender ++ "/" ++ cid

/-- **The id, or the refusal**: the sender must be a name (not empty, no `/`), the call id not empty. -/
def mint (sender cid : String) : Except Refusal String :=
  if sender = "" then .error .emptySender
  else if '/' ∈ sender.toList then .error .slashInSender
  else if cid = "" then .error .emptyCid
  else .ok (mintId sender cid)

/-- **A replay is the same id**: equal calls (same sender, same call id) give equal ids. -/
theorem mintId_congr (s s' c c' : String) (hs : s = s') (hc : c = c') : mintId s c = mintId s' c' := by
  subst hs; subst hc; rfl

/-- Witness: the same call twice. -/
example : mintId "cookie" "call_1" = mintId "cookie" "call_1" := mintId_congr _ _ _ _ rfl rfl

/-- Every id is the prefix and a rest: it starts with `agent:`. -/
theorem mintId_prefix (s c : String) : mintId s c = prefixOf ++ (s ++ "/" ++ c) := by
  simp [mintId, String.append_assoc]

/-- Witness. -/
example : mintId "cookie" "call_1" = "agent:" ++ "cookie/call_1" := by rfl

/-- Splitting at the first `/` of a list: the two halves are determined when the first half has no `/`. -/
theorem split_slash (l1 l2 c c' : List Char) (h1 : '/' ∉ l1) (h2 : '/' ∉ l2) (h : l1 ++ '/' :: c = l2 ++ '/' :: c') : l1 = l2 ∧ c = c' := by
  induction l1 generalizing l2 with
  | nil =>
    cases l2 with
    | nil => simpa using h
    | cons b bs =>
      simp only [List.nil_append, List.cons_append, List.cons.injEq] at h
      exact absurd (by rw [← h.1]; exact List.mem_cons_self) h2
  | cons a as ih =>
    cases l2 with
    | nil =>
      simp only [List.cons_append, List.nil_append, List.cons.injEq] at h
      exact absurd (by rw [h.1]; exact List.mem_cons_self) h1
    | cons b bs =>
      simp only [List.cons_append, List.cons.injEq] at h
      obtain ⟨hab, hrest⟩ := h
      have h1' : '/' ∉ as := fun m => h1 (List.mem_cons_of_mem _ m)
      have h2' : '/' ∉ bs := fun m => h2 (List.mem_cons_of_mem _ m)
      have := ih bs h1' h2' hrest
      subst hab
      exact ⟨by rw [this.1], this.2⟩

/-- The characters of an id. -/
theorem mintId_toList (s c : String) : (mintId s c).toList = prefixOf.toList ++ s.toList ++ '/' :: c.toList := by
  simp [mintId, String.toList_append]

/-- **Calls that differ give ids that differ**: two ids are equal only when the senders are equal and the call ids are equal, for every sender without a `/`. -/
theorem mintId_injective (s s' c c' : String) (hs : '/' ∉ s.toList) (hs' : '/' ∉ s'.toList) (h : mintId s c = mintId s' c') : s = s' ∧ c = c' := by
  have h' := congrArg String.toList h
  rw [mintId_toList, mintId_toList, List.append_assoc, List.append_assoc] at h'
  have h2 := List.append_cancel_left h'
  have := split_slash _ _ _ _ hs hs' h2
  exact ⟨String.toList_injective this.1, String.toList_injective this.2⟩

/-- Witness: two calls that differ in the call id, and two that differ in the sender, have different ids. -/
example : mintId "cookie" "call_1" ≠ mintId "cookie" "call_2" := by decide +kernel

/-- Why the sender holds no `/`: with one, two different calls collide. -/
example : mintId "a" "b/c" = mintId "a/b" "c" := by decide +kernel

example : '/' ∉ "a".toList := by decide

/-- **An id is minted exactly for a named sender and a non-empty call id**, and then it is `mintId`. -/
theorem mint_ok_iff (s c : String) (id : String) :
    mint s c = .ok id ↔ (s ≠ "" ∧ '/' ∉ s.toList ∧ c ≠ "" ∧ id = mintId s c) := by
  unfold mint
  by_cases h1 : s = ""
  · simp [h1]
  by_cases h2 : '/' ∈ s.toList
  · simp [h1, h2]
  by_cases h3 : c = ""
  · simp [h1, h2, h3]
  simp [h1, h2, h3, eq_comm]

/-- Witness: a named sender with a call id has an id; an empty sender, a sender with a slash and an empty call id are refused. -/
example : mint "cookie" "call_1" = .ok "agent:cookie/call_1" := by rfl

example : mint "" "c" = .error .emptySender := by rfl

example : mint "a/b" "c" = .error .slashInSender := by rfl

example : mint "a" "" = .error .emptyCid := by rfl

/-- **The refusing function is injective too**: two accepted calls with the same id are the same call. -/
theorem mint_injective (s s' c c' id : String) (h : mint s c = .ok id) (h' : mint s' c' = .ok id) : s = s' ∧ c = c' := by
  obtain ⟨_, hs, _, e⟩ := (mint_ok_iff s c id).mp h
  obtain ⟨_, hs', _, e'⟩ := (mint_ok_iff s' c' id).mp h'
  exact mintId_injective s s' c c' hs hs' (e.symm.trans e')

/-- Witness: the hypotheses can hold. -/
example : ∃ id, mint "cookie" "call_1" = .ok id ∧ mint "cookie" "call_1" = .ok id := ⟨_, rfl, rfl⟩

end LungSpec.SendId
