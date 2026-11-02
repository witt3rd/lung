import LungSpec.Topology
import LungSpec.Actor
/-! # Delivery: the durable record is the delivery (rung-fleet props 4)

A completion, a hand-off or an escalation has been delivered when the receiving host's record holds it,
and not before. Delivery is **idempotent by correlation id** (the same message delivered twice, as after a
retry or a restart of the sender, is one line in the record), and the receipt a sender gets back names the
record line and must be consumed **exactly once**. Locked specification.
-/
namespace LungSpec

/-- A message with its correlation id, minted by the sender and stable across retries. -/
structure Msg where
  cid     : Nat
  sender  : ActorId
  payload : Payload

/-- The receipt: which record line holds the message. -/
structure Receipt where
  cid  : Nat
  line : Nat

/-- Deliver into the receiving host's record. A message whose id is already there adds nothing, and its
receipt names the existing line. -/
def deliver (rec : List Msg) (m : Msg) : List Msg × Receipt :=
  match rec.findIdx? (fun x => x.cid == m.cid) with
  | some i => (rec, ⟨m.cid, i⟩)
  | none => (rec ++ [m], ⟨m.cid, rec.length⟩)

/-- No two lines share a correlation id. -/
def Fresh (rec : List Msg) : Prop := (rec.map (·.cid)).Nodup

/-- **Delivery is idempotent**: delivering the same message again changes nothing. -/
theorem deliver_idempotent (rec : List Msg) (m : Msg) :
    (deliver (deliver rec m).1 m).1 = (deliver rec m).1 := by
  unfold deliver
  cases h : rec.findIdx? (fun x => x.cid == m.cid) with
  | some i => simp [h]
  | none =>
    simp only []
    have : (rec ++ [m]).findIdx? (fun x => x.cid == m.cid) = some rec.length := by
      rw [List.findIdx?_append]
      have hn : rec.findIdx? (fun x => x.cid == m.cid) = none := h
      simp [hn, List.findIdx?_cons]
    simp [this]

/-- Retries any number of times leave one line. -/
theorem deliver_many (rec : List Msg) (m : Msg) (n : Nat) :
    ((List.replicate (n + 1) m).foldl (fun r x => (deliver r x).1) rec) = (deliver rec m).1 := by
  induction n generalizing rec with
  | zero => simp
  | succ n ih =>
    rw [List.replicate_succ, List.foldl_cons, ih]
    exact deliver_idempotent rec m

/-- **The receipt names a line that holds the message**: delivery has happened when the record holds it. -/
theorem receipt_names_the_line (rec : List Msg) (m : Msg) :
    ∃ x, (deliver rec m).1[(deliver rec m).2.line]? = some x ∧ x.cid = m.cid := by
  unfold deliver
  cases h : rec.findIdx? (fun x => x.cid == m.cid) with
  | some i =>
    obtain ⟨hlt, hp, _⟩ := List.findIdx?_eq_some_iff_getElem.mp h
    refine ⟨rec[i], by simp [hlt], ?_⟩
    simpa using hp
  | none => exact ⟨m, by simp, rfl⟩

/-- Delivery never reorders or drops: the old record is a prefix of the new one (append-only). -/
theorem deliver_append_only (rec : List Msg) (m : Msg) : rec <+: (deliver rec m).1 := by
  unfold deliver
  cases rec.findIdx? (fun x => x.cid == m.cid) <;> simp [List.prefix_append]

/-- Correlation ids stay unique: delivery preserves `Fresh`. -/
theorem deliver_fresh (rec : List Msg) (m : Msg) (h : Fresh rec) : Fresh (deliver rec m).1 := by
  unfold deliver
  cases hf : rec.findIdx? (fun x => x.cid == m.cid) with
  | some i => simpa [hf] using h
  | none =>
    have hn : ∀ x ∈ rec, x.cid ≠ m.cid := by
      intro x hx hc
      have := List.findIdx?_eq_none_iff.mp hf x hx
      simp [hc] at this
    simp only [Fresh, List.map_append, List.map_cons, List.map_nil, List.nodup_append] at h ⊢
    refine ⟨h, by simp, ?_⟩
    intro a ha b hb hab
    simp at hb; subst hb
    obtain ⟨x, hx, rfl⟩ := List.mem_map.mp ha
    exact hn x hx hab

/-! ### Receipts are consumed exactly once -/

/-- Receipts a sender holds and has not yet consumed (recorded, handed on, or explicitly dropped). -/
abbrev Pending := List Nat

/-- Taking a receipt: the same correlation id is the same receipt. -/
def issue (p : Pending) (r : Receipt) : Pending := if r.cid ∈ p then p else p ++ [r.cid]

/-- Consume a receipt: it must be outstanding. -/
def consume (p : Pending) (c : Nat) : Option Pending := if c ∈ p then some (p.erase c) else none

theorem issue_nodup (p : Pending) (r : Receipt) (h : p.Nodup) : (issue p r).Nodup := by
  unfold issue; split
  · exact h
  · rename_i hn; simp [List.nodup_append, h]; intro a ha; exact fun e => hn (e ▸ ha)

/-- **A receipt is consumed exactly once**: the second attempt finds nothing. -/
theorem consume_once (p : Pending) (c : Nat) (h : p.Nodup) :
    (consume p c).bind (fun q => consume q c) = none := by
  unfold consume
  by_cases hc : c ∈ p
  · simp [hc, h, List.Nodup.mem_erase_iff]
  · simp [hc]

/-- Nothing is consumed that was not issued. -/
theorem consume_needs_issue (p : Pending) (c : Nat) (q : Pending) (h : consume p c = some q) : c ∈ p := by
  unfold consume at h; split at h
  · assumption
  · cases h

end LungSpec
