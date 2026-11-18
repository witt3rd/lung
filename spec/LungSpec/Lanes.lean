/-! # LungSpec.Lanes: reserved capacity for a lane, and the claim rule that goes with it (decision 0057, "Local fleet"), as a pure spec

STATUS: unwired (nothing imports it; no `impl/` binds it yet). The spec lands first, the wiring after.

An interactive item cannot wait behind the batch pressure gate of a busy host. A LANE is a name with RESERVED capacity (slots and memory held back from batch work). Nothing here names a host, a vendor or a kind of work:
a lane's name and its numbers are DATA (the host profile); no lane declared is today's behaviour. The batch pressure gate is the caller's typed `Bool` (`DispatchHostRead.verdict`); this module only says where it is consulted.

* `Lane` (`name`, `reservedSlots`, `reservedMemGb`), `Host` (`slots`, `memGb`, `running`: the lane and the memory of each running item).
* `free lanes h lane`: what the lane may still use: its own reservation minus what it runs (never below 0), plus the host's UNRESERVED remainder (what the host has free, minus every lane's unused reservation). A lane
  that is not declared has no reservation and sees only the remainder.
* `admits lanes h lane needMem batchGate` (the verb is `admits`, not the bare word, which the forbidden-construct scan refuses): an item of a RESERVED lane is let in when one slot and `needMem` fit in `free`, WITHOUT
  consulting `batchGate`; an item of any other lane when they fit AND `batchGate` allows.

Proved, each beside a non-vacuity witness: `admit_no_lanes_is_gate` (no lane declared: the gate and the fit, today's rule), `admit_reserved_ignores_gate` (a reserved lane with room is let in when the gate refuses),
`admit_batch_leaves_reservation` (batch work is let in only if every lane's unused reservation still fits beside it; `own_le_held` says one lane's unused reservation is part of the held total), `admit_reserved_bounded` (what a lane
may still use is at most its reservation plus the unreserved remainder), `lanes_monotone_in_reservation` (growing a reservation never lets more batch work in), `admit_total`.

Not proved: that `Host.running` is the truth about the host (the caller's typed data), and that the caller's `batchGate` is the pressure verdict (a port). -/
namespace LungSpec.Lanes

/-- A lane with reserved capacity: its name, and the slots and memory (GiB) held back for it. -/
structure Lane where
  /-- The lane's name (data). -/
  name : String
  /-- Slots held back for the lane. -/
  reservedSlots : Nat
  /-- Memory (GiB) held back for the lane. -/
  reservedMemGb : Nat

/-- A host: its slots and memory (GiB), and the lane and memory of each running item. -/
structure Host where
  /-- Slots the host has. -/
  slots : Nat
  /-- Memory (GiB) the host has. -/
  memGb : Nat
  /-- Each running item: its lane and its memory (GiB). -/
  running : List (String × Nat)

/-- What one running item weighs in one dimension (slots: 1 each; memory: its own). -/
abbrev Weight := String × Nat → Nat

/-- A running item takes one slot. -/
def slotW : Weight := fun _ => 1

/-- A running item takes its memory. -/
def memW : Weight := fun e => e.2

/-- The total weight of the running items. -/
def tot (f : Weight) (r : List (String × Nat)) : Nat := (r.map f).sum

/-- The weight of the running items of one lane. -/
def use (f : Weight) (r : List (String × Nat)) (lane : String) : Nat := ((r.filter fun e => e.1 == lane).map f).sum

/-- The total unused reservation of the declared lanes in one dimension (`res` picks the dimension). Each lane's use is counted once: the items of a lane are taken out before the next lane is looked at. -/
def held (f : Weight) (res : Lane → Nat) : List Lane → List (String × Nat) → Nat
  | [], _ => 0
  | l :: ls, r => (res l - use f r l.name) + held f res ls (r.filter fun e => !(e.1 == l.name))

/-- The reservation of the first declared lane of this name; 0 for a name that is not declared. -/
def resOf (res : Lane → Nat) (lanes : List Lane) (lane : String) : Nat :=
  match lanes.find? (fun l => l.name == lane) with
  | some l => res l
  | none => 0

/-- Is the lane declared (does it have a reservation)? -/
def isReserved (lanes : List Lane) (lane : String) : Bool := lanes.any fun l => l.name == lane

/-- The lane's own unused reservation in one dimension. -/
def own (f : Weight) (res : Lane → Nat) (lanes : List Lane) (r : List (String × Nat)) (lane : String) : Nat :=
  resOf res lanes lane - use f r lane

/-- The host's unreserved remainder in one dimension: what the host has free, minus every lane's unused reservation. -/
def spare (f : Weight) (res : Lane → Nat) (lanes : List Lane) (cap : Nat) (r : List (String × Nat)) : Nat :=
  (cap - tot f r) - held f res lanes r

/-- What the lane may still use, in one dimension: its own unused reservation plus the unreserved remainder. -/
def comp (f : Weight) (res : Lane → Nat) (lanes : List Lane) (cap : Nat) (r : List (String × Nat)) (lane : String) : Nat :=
  own f res lanes r lane + spare f res lanes cap r

/-- The slots and the memory (GiB) the lane may still use. -/
def free (lanes : List Lane) (h : Host) (lane : String) : Nat × Nat :=
  (comp slotW (·.reservedSlots) lanes h.slots h.running lane, comp memW (·.reservedMemGb) lanes h.memGb h.running lane)

/-- The claim rule. A reserved lane's item is let in when one slot and `needMem` fit in `free lanes h lane`, and the batch gate is NOT consulted; any other lane's item needs the fit AND the gate. -/
def admits (lanes : List Lane) (h : Host) (lane : String) (needMem : Nat) (batchGate : Bool) : Bool :=
  (decide (1 ≤ (free lanes h lane).1) && decide (needMem ≤ (free lanes h lane).2)) && (isReserved lanes lane || batchGate)

/-! ## Lemmas on the sums -/

theorem tot_split (f : Weight) (a : String) (r : List (String × Nat)) :
    tot f r = use f r a + tot f (r.filter fun e => !(e.1 == a)) := by
  induction r with
  | nil => simp [tot, use]
  | cons e t ih =>
    by_cases h : e.1 == a
    · simp only [tot, use, List.filter_cons, List.map_cons, List.sum_cons, h, ite_true, Bool.not_true] at *
      simp only [Bool.false_eq_true, ite_false]
      omega
    · simp only [tot, use, List.filter_cons, List.map_cons, List.sum_cons, h] at *
      simp only [Bool.false_eq_true, ite_false, Bool.not_false, ite_true, List.map_cons, List.sum_cons]
      omega

theorem held_ge (f : Weight) (res : Lane → Nat) (lanes : List Lane) :
    ∀ r : List (String × Nat), (lanes.map res).sum ≤ held f res lanes r + tot f r := by
  induction lanes with
  | nil => intro r; simp
  | cons l ls ih =>
    intro r
    have h1 := ih (r.filter fun e => !(e.1 == l.name))
    have h2 := tot_split f l.name r
    simp only [held, List.map_cons, List.sum_cons]
    omega

theorem own_le_held (f : Weight) (res : Lane → Nat) (lanes : List Lane) (lane : String) :
    ∀ r : List (String × Nat), own f res lanes r lane ≤ held f res lanes r := by
  induction lanes with
  | nil => intro r; simp [own, resOf]
  | cons l ls ih =>
    intro r
    by_cases hn : l.name == lane
    · have : l.name = lane := by simpa using hn
      subst this
      simp [own, resOf, held]
    · have hne : (lane == l.name) = false := by
        cases h : (lane == l.name)
        · rfl
        · exact absurd (by simpa using (beq_iff_eq.mp h).symm) (by simpa using hn)
      have hu : use f (r.filter fun e => !(e.1 == l.name)) lane = use f r lane := by
        simp only [use, List.filter_filter]
        congr 2
        apply List.filter_congr
        intro e _
        by_cases he : e.1 == lane
        · have : e.1 = lane := by simpa using he
          subst this
          simp [hne]
        · simp [he]
      have := ih (r.filter fun e => !(e.1 == l.name))
      have hn' : (l.name == lane) = false := by simpa using hn
      have hres : resOf res (l :: ls) lane = resOf res ls lane := by
        unfold resOf
        rw [List.find?_cons_of_neg (by simpa using hn')]
      simp only [own, held] at *
      rw [hres, ← hu]
      omega

theorem resOf_unreserved (res : Lane → Nat) (lanes : List Lane) (lane : String) (h : isReserved lanes lane = false) :
    resOf res lanes lane = 0 := by
  induction lanes with
  | nil => simp [resOf]
  | cons l ls ih =>
    have h' : (l.name == lane) = false ∧ isReserved ls lane = false := by
      simpa [isReserved, Bool.or_eq_false_iff] using h
    simp only [resOf, List.find?_cons, h'.1] at *
    exact ih h'.2

/-! ## The theorems -/

/-- With no lane declared, `admits` is the batch gate and the fit of the host (today's rule). -/
theorem admit_no_lanes_is_gate (h : Host) (lane : String) (needMem : Nat) (g : Bool) :
    admits [] h lane needMem g =
      ((decide (1 ≤ h.slots - tot slotW h.running) && decide (needMem ≤ h.memGb - tot memW h.running)) && g) := by
  simp [admits, free, comp, own, spare, held, resOf, isReserved]

/-- Witness: with no lane, a host with room is let in exactly when the gate allows. -/
example : admits [] ⟨4, 16, [("x", 4)]⟩ "x" 4 true = true ∧ admits [] ⟨4, 16, [("x", 4)]⟩ "x" 4 false = false := by decide +kernel

/-- A reserved lane does not consult the batch gate. -/
theorem admit_reserved_ignores_gate (lanes : List Lane) (h : Host) (lane : String) (needMem : Nat) (g : Bool)
    (hr : isReserved lanes lane = true) : admits lanes h lane needMem g = admits lanes h lane needMem true := by
  simp [admits, hr]

/-- Witness: a busy host (the gate refuses) lets the reserved lane's item through, and the same item of an undeclared lane is refused. -/
example :
    admits [⟨"i", 1, 4⟩] ⟨4, 16, [("b", 4), ("b", 4)]⟩ "i" 4 false = true ∧
    admits [⟨"i", 1, 4⟩] ⟨4, 16, [("b", 4), ("b", 4)]⟩ "b" 4 false = false := by decide +kernel

/-- Batch work (a lane with no reservation) is let in only when every lane's unused reservation still fits beside it, in slots and in memory. -/
theorem admit_batch_leaves_reservation (lanes : List Lane) (h : Host) (lane : String) (needMem : Nat) (g : Bool)
    (hb : isReserved lanes lane = false) (ha : admits lanes h lane needMem g = true) :
    tot slotW h.running + 1 + held slotW (·.reservedSlots) lanes h.running ≤ h.slots ∧
    needMem ≤ h.memGb - (tot memW h.running + held memW (·.reservedMemGb) lanes h.running) := by
  simp only [admits, free, comp, own, spare, resOf_unreserved _ _ _ hb, hb, Bool.false_or, Bool.and_eq_true,
    decide_eq_true_eq] at ha
  omega

/-- Witness: a host with 4 slots, 1 held for lane `i` (unused), 2 running: one more batch item fits, a second does not. -/
example :
    admits [⟨"i", 1, 4⟩] ⟨4, 16, [("b", 4), ("b", 4)]⟩ "b" 4 true = true ∧
    admits [⟨"i", 1, 4⟩] ⟨4, 16, [("b", 4), ("b", 4), ("b", 4)]⟩ "b" 4 true = false := by decide +kernel

/-- What a lane may still use is at most its reservation plus the host's unreserved remainder (the host's size minus every reservation), in slots and in memory. -/
theorem admit_reserved_bounded (lanes : List Lane) (h : Host) (lane : String) :
    (free lanes h lane).1 ≤ resOf (·.reservedSlots) lanes lane + (h.slots - (lanes.map (·.reservedSlots)).sum) ∧
    (free lanes h lane).2 ≤ resOf (·.reservedMemGb) lanes lane + (h.memGb - (lanes.map (·.reservedMemGb)).sum) := by
  have h1 := held_ge slotW (·.reservedSlots) lanes h.running
  have h2 := held_ge memW (·.reservedMemGb) lanes h.running
  simp only [free, comp, own, spare]
  omega

/-- Witness: lane `i` (1 slot, 4 GiB) on a 4-slot, 16-GiB host with nothing running may use 4 slots and 16 GiB: the reservation 1 plus the remainder 3, and 4 plus 12. -/
example : free [⟨"i", 1, 4⟩] ⟨4, 16, []⟩ "i" = (4, 16) := by decide +kernel

/-- Raising the reservation of the lane named `n` by `ks` slots and `km` GiB. -/
def grow (n : String) (ks km : Nat) (lanes : List Lane) : List Lane :=
  lanes.map fun l => if l.name == n then { l with reservedSlots := l.reservedSlots + ks, reservedMemGb := l.reservedMemGb + km } else l

theorem held_grow (f : Weight) (res res' : Lane → Nat) (n : String) (ks km : Nat)
    (hres : ∀ l : Lane, res l ≤ res' (if l.name == n then { l with reservedSlots := l.reservedSlots + ks, reservedMemGb := l.reservedMemGb + km } else l))
    (lanes : List Lane) :
    ∀ r : List (String × Nat), held f res lanes r ≤ held f res' (grow n ks km lanes) r := by
  induction lanes with
  | nil => intro r; simp [held, grow]
  | cons l ls ih =>
    intro r
    have h1 := ih (r.filter fun e => !(e.1 == l.name))
    have h2 := hres l
    have hname : ∀ l : Lane, (if l.name == n then { l with reservedSlots := l.reservedSlots + ks, reservedMemGb := l.reservedMemGb + km } else l).name = l.name := by
      intro l; split <;> rfl
    simp only [grow, List.map_cons, held, hname] at *
    omega

theorem isReserved_grow (n : String) (ks km : Nat) (lanes : List Lane) (lane : String) :
    isReserved (grow n ks km lanes) lane = isReserved lanes lane := by
  induction lanes with
  | nil => simp [grow, isReserved]
  | cons l ls ih =>
    have hname : (if l.name == n then { l with reservedSlots := l.reservedSlots + ks, reservedMemGb := l.reservedMemGb + km } else l).name = l.name := by
      split <;> rfl
    simp only [grow, isReserved, List.map_cons, List.any_cons, hname] at *
    rw [ih]

/-- Growing a reservation never lets more batch work in: what the grown lanes let in of an undeclared lane, the original lanes let in too. -/
theorem lanes_monotone_in_reservation (lanes : List Lane) (n : String) (ks km : Nat) (h : Host) (lane : String)
    (needMem : Nat) (g : Bool) (hb : isReserved lanes lane = false)
    (ha : admits (grow n ks km lanes) h lane needMem g = true) : admits lanes h lane needMem g = true := by
  have hb' : isReserved (grow n ks km lanes) lane = false := by rw [isReserved_grow]; exact hb
  have e1 : held slotW (·.reservedSlots) lanes h.running ≤ held slotW (·.reservedSlots) (grow n ks km lanes) h.running :=
    held_grow slotW (·.reservedSlots) (·.reservedSlots) n ks km (by intro l; split <;> simp) lanes h.running
  have e2 : held memW (·.reservedMemGb) lanes h.running ≤ held memW (·.reservedMemGb) (grow n ks km lanes) h.running :=
    held_grow memW (·.reservedMemGb) (·.reservedMemGb) n ks km (by intro l; split <;> simp) lanes h.running
  simp only [admits, free, comp, own, spare, resOf_unreserved _ _ _ hb, resOf_unreserved _ _ _ hb', hb, hb',
    Bool.false_or, Bool.and_eq_true, decide_eq_true_eq] at ha ⊢
  obtain ⟨⟨a1, a2⟩, a3⟩ := ha
  exact ⟨⟨by omega, by omega⟩, a3⟩

/-- Witness: lane `i` holding 1 slot lets a batch item in on a 3-slot host with 1 batch item running; growing the reservation to 2 refuses it (the converse of the monotone direction, so the hypothesis is not vacuous). -/
example :
    admits [⟨"i", 1, 0⟩] ⟨3, 16, [("b", 1)]⟩ "b" 1 true = true ∧
    admits (grow "i" 1 0 [⟨"i", 1, 0⟩]) ⟨3, 16, [("b", 1)]⟩ "b" 1 true = false := by decide +kernel

/-- `admits` answers for every input. -/
theorem admit_total (lanes : List Lane) (h : Host) (lane : String) (needMem : Nat) (g : Bool) :
    ∃ b : Bool, admits lanes h lane needMem g = b := ⟨_, rfl⟩

/-- Witness: an answer on a concrete host. -/
example : ∃ b : Bool, admits [⟨"i", 1, 4⟩] ⟨4, 16, []⟩ "i" 4 false = b := admit_total _ _ _ _ _

end LungSpec.Lanes
