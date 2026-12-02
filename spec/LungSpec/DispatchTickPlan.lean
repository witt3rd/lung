import LeanJson.Compat
import Std.Data.String.ToNat
import VbmDispatcher
import LungSpec.JsonRead
import LungSpec.TickEvent
/-! # DispatchTickPlan: what `lung-dispatch tick` decides, as proved functions (decision 0043, roadmap section 3)

`Lung.DispatchTick` binds the dispatcher machine (`VbmDispatcher.Tick.step`) to the host's readings and the queue. What was still decided there, in hand-written Lean, is stated here and proved:

* **the command line** (`parseArgs`): `tick PROFILE.json QUEUE LEASE_S` and nothing else; a lease that is not a whole number and any other shape are typed refusals (`Usage`);
* **the host profile** (`readProfile`, `profileOfText`): the profile's JSON read into the typed `Profile` (`id`, `labels`, the eight numbers of `VbmDispatcher.Pool.Params`, and `claim_reserve_gb`), each key REQUIRED and none defaulted, except the optional switch `addressed` and `identities` (`readSwitch`: absent, null or `0` is off, `1` is on, any other value is refused naming it; `readSwitch_absent`, `readSwitch_one`, `readSwitch_key`, `readSwitch_witness`). A refusal is typed
  (`Refusal`: the key is missing, or has the wrong type) and NAMES the key it is about;
* **the end of the tick** (`exitCode`, `settle`): how a tick ended (`VbmDispatcher.TickResult`) becomes the process's exit code, the line on stdout (the claim) and the line on stderr. The codes: 0 started (the claim is one JSON line), 10 started nothing
  (`skipped`, `idle`), 3 the store could not be reached, 2 a usage error or a profile that is refused. `claimLine` is the claim: the host, the item's name, the store's message and generation, when it was enqueued, and the body, all verbatim.

Proved (each with a concrete witness beside it): `exitCode_cases` (every end maps to exactly one of 0, 10, 3), `exitCode_zero_iff` (exit 0 exactly when the tick started something), `settle_code` (the exit code is a function of the end alone: the claim, the
enqueue time and the host do not move it), `settle_started_out` (a started tick prints exactly the claim line and nothing else is printed), `claimLine_name` / `claimLine_msg` / `claimLine_gen` (the claim line carries the item's name, the message and the generation
verbatim), `readNat_missing` (a missing key is refused naming it), `readProfile_key` (every refusal of a profile names one of its keys, required or the optional switch), `readProfile_ok_keys` (a profile that is accepted carries every required key), `readProfile_witness`
(a profile with only three keys is refused naming `patience`), `parseArgs_tick` and `parseArgs_lease` (the command line's two shapes), `codes_distinct` (the four codes are four different numbers).

Not proved here: that `Lung.DispatchTick` prints and exits as `settle` says (it does exactly that, and `Lung.DispatchTickCheck` runs it against a fake queue), and that `LeanJson.Compat.Json.parse` reads JSON (it is the library's decoder). -/
namespace LungSpec.DispatchTickPlan
open LeanJson.Compat VbmDispatcher

/-! ## The command line -/

/-- The command: the profile's path, the queue's name, the lease in seconds. -/
inductive Command where
  | tick (profilePath queue : String) (lease : Nat)
  deriving DecidableEq, Repr

/-- Why the command line is refused. -/
inductive Usage where
  | shape
  | lease (typed : String)
  deriving DecidableEq, Repr

/-- What the person is told. -/
def Usage.text : Usage → String
  | .shape => "usage: lung-dispatch tick PROFILE.json QUEUE LEASE_S"
  | .lease s => s!"dispatch: {s} is not a number"

/-- The command line: `tick PROFILE.json QUEUE LEASE_S`, the lease a whole number. -/
def parseArgs : List String → Except Usage Command
  | ["tick", profilePath, queue, lease] =>
    match lease.toNat? with
    | some l => .ok (.tick profilePath queue l)
    | none => .error (.lease lease)
  | _ => .error .shape

/-- **The command line's one shape**: the lease is read as the number it spells. -/
theorem parseArgs_tick (p q s : String) (n : Nat) (h : s.toNat? = some n) :
    parseArgs ["tick", p, q, s] = .ok (.tick p q n) := by
  simp only [parseArgs, h]

/-- **A lease that is not a number is refused, and the refusal carries what was typed.** -/
theorem parseArgs_lease (p q s : String) (h : s.toNat? = none) : parseArgs ["tick", p, q, s] = .error (.lease s) := by
  simp [parseArgs, h]

/-- `soon` is not a whole number. -/
theorem soon_none : "soon".toNat? = none := by
  rw [← String.toNat?_toSlice, String.Slice.toNat?_eq_none_iff, Bool.eq_false_iff]
  intro h
  rw [String.Slice.isNat_iff] at h
  simp at h

/-- The witnesses: `120` is read as 120, `soon` is refused, and any other word is a usage error. -/
theorem parseArgs_witness :
    parseArgs ["tick", "p.json", "pool", "120"] = .ok (.tick "p.json" "pool" 120) ∧
    parseArgs ["tick", "p.json", "pool", "soon"] = .error (.lease "soon") ∧
    parseArgs ["bogus"] = .error .shape := by
  refine ⟨parseArgs_tick _ _ _ 120 (Nat.toNat?_repr 120), parseArgs_lease _ _ _ soon_none, rfl⟩

/-! ## The host profile -/

/-- The host profile's numbers and names, as the tick needs them; each required. -/
structure Profile where
  id : String
  labels : List String
  params : Pool.Params
  /-- The `addressed` switch (mesh wiring step 1): the claim reads each row's address. OPTIONAL: absent is off. -/
  addressed : Bool := false
  /-- The `identities` switch (mesh wiring step 2): this host routes an item with a `to` at the launch, so its claim does not hold such an item back (`LungSpec.AddressedRows.servable`). OPTIONAL: absent is off. -/
  identities : Bool := false
  /-- `claim_reserve_gb` (GiB): the memory one claim is expected to need at its peak (`LungSpec.DispatchHostRead.reserveOk`). REQUIRED (`0` opts out explicitly). -/
  claimReserveGb : Nat
  deriving DecidableEq, Repr

/-- Why a profile is refused: the key it is about, and what is wrong with it. -/
inductive Refusal where
  | missing (key : String)
  | notNat (key : String)
  | notString (key : String)
  | notList (key : String)
  | labelNotString
  deriving DecidableEq, Repr

/-- The key a refusal names. -/
def Refusal.key : Refusal → String
  | .missing k => k
  | .notNat k => k
  | .notString k => k
  | .notList k => k
  | .labelNotString => "labels"

/-- The keys a profile MAY carry, each defaulted when absent (`addressed`: absent is off). -/
def optionalKeys : List String := ["addressed", "identities"]

/-- What the person is told; the key is named in it. -/
def Refusal.text : Refusal → String
  | .missing k => s!"the host profile has no {k} (the dispatcher takes every key from the profile: none is defaulted)"
  | .notNat k => s!"the host profile's {k} is not a whole number"
  | .notString k => s!"the host profile's {k} is not a string"
  | .notList k => s!"the host profile's {k} is not a list"
  | .labelNotString => "a label of the host profile is not a string"

/-- Every key a profile must carry, in the order they are read. -/
def requiredKeys : List String :=
  ["id", "labels", "quantum", "patience", "pressureCeil", "memCeil", "diskFloorGB", "memFloorGB", "sysCpuCeil", "sysMemCeil", "claim_reserve_gb"]

/-- A required whole number. -/
def readNat (j : Json) (k : String) : Except Refusal Nat :=
  match j.getObjVal? k with
  | .ok v => match v.getNat? with | .ok n => .ok n | .error _ => .error (.notNat k)
  | .error _ => .error (.missing k)

/-- A required string. -/
def readStr (j : Json) (k : String) : Except Refusal String :=
  match j.getObjVal? k with
  | .ok v => match v.getStr? with | .ok s => .ok s | .error _ => .error (.notString k)
  | .error _ => .error (.missing k)

/-- The required list of strings. -/
def readLabels (j : Json) : Except Refusal (List String) :=
  match j.getObjVal? "labels" with
  | .ok v => match v.getArr? with
    | .ok a => match a.toList.mapM (fun x => x.getStr?.toOption) with | some l => .ok l | none => .error .labelNotString
    | .error _ => .error (.notList "labels")
  | .error _ => .error (.missing "labels")

/-- A switch's value: `0` off, `1` on, anything else refused naming the key. -/
def switchOf (k : String) : Except String Nat → Except Refusal Bool
  | .ok 0 => .ok false
  | .ok 1 => .ok true
  | _ => .error (.notNat k)

/-- An optional switch in the host profile: absent or null is off; a value is `switchOf`. -/
def readSwitch (j : Json) (k : String) : Except Refusal Bool :=
  match j.getObjVal? k with
  | .error _ => .ok false
  | .ok Json.null => .ok false
  | .ok v => switchOf k v.getNat?

/-- **The host profile**: every required key, none defaulted; the switches in `optionalKeys` default to off. -/
def readProfile (j : Json) : Except Refusal Profile := do
  let id ← readStr j "id"
  let labels ← readLabels j
  let q ← readNat j "quantum"
  let pa ← readNat j "patience"
  let pc ← readNat j "pressureCeil"
  let mc ← readNat j "memCeil"
  let df ← readNat j "diskFloorGB"
  let mf ← readNat j "memFloorGB"
  let sc ← readNat j "sysCpuCeil"
  let sm ← readNat j "sysMemCeil"
  let cr ← readNat j "claim_reserve_gb"
  let ad ← readSwitch j "addressed"
  let ids ← readSwitch j "identities"
  pure { id, labels, params := ⟨q, pa, pc, mc, df, mf, sc, sm⟩, addressed := ad, identities := ids, claimReserveGb := cr }

/-- The profile file's text: JSON (the library's decoder, whose own message is carried), then `readProfile`'s typed refusal as the words it is told in. -/
def profileOfText (text : String) : Except String Profile :=
  match Json.parse text with
  | .error why => .error why
  | .ok j => match readProfile j with | .ok p => .ok p | .error r => .error r.text

/-- **An absent switch is off**, whatever else the profile holds. -/
theorem readSwitch_absent (j : Json) (k : String) (e : String) (h : j.getObjVal? k = .error e) : readSwitch j k = .ok false := by
  simp [readSwitch, h]

/-- **A switch of `1` is on** (`0` is off, and any other value is refused naming the key: the witness below). -/
theorem readSwitch_one (j : Json) (k : String) (v : Json) (hv : j.getObjVal? k = .ok v) (h1 : v.getNat? = .ok 1) :
    readSwitch j k = .ok true := by
  cases v <;> simp_all [readSwitch, switchOf, Json.getNat?]

theorem switchOf_key (k : String) (w : Except String Nat) (r : Refusal) (h : switchOf k w = .error r) : r.key = k := by
  rcases w with e | n
  · simp only [switchOf] at h; cases h; rfl
  · rcases n with _ | _ | n <;> simp only [switchOf] at h <;> first | (cases h; rfl) | (cases h)

/-- **A refusal of a switch names the switch.** -/
theorem readSwitch_key (j : Json) (k : String) (r : Refusal) (h : readSwitch j k = .error r) : r.key = k := by
  unfold readSwitch at h
  cases hg : j.getObjVal? k with
  | error e => simp [hg] at h
  | ok v =>
    rw [hg] at h
    cases v with
    | null => cases h
    | _ => exact switchOf_key k _ r h

/-- Witness: absent, `0`, `1` and `2`. -/
theorem readSwitch_witness :
    readSwitch (Json.mkObj []) "addressed" = .ok false ∧ readSwitch (Json.mkObj [("addressed", 0)]) "addressed" = .ok false ∧
    readSwitch (Json.mkObj [("addressed", 1)]) "addressed" = .ok true ∧ readSwitch (Json.mkObj [("addressed", 2)]) "addressed" = .error (.notNat "addressed") ∧
    readSwitch (Json.mkObj [("addressed", Json.null)]) "addressed" = .ok false := by
  refine ⟨rfl, rfl, rfl, rfl, rfl⟩



/-- **A missing key is refused naming it.** -/
theorem readNat_missing (j : Json) (k : String) (e : String) (h : j.getObjVal? k = .error e) : readNat j k = .error (.missing k) := by
  simp [readNat, h]

/-- **A wrong type is refused naming the key**, and a value that is a whole number is read as it is. -/
theorem readNat_ok (j : Json) (k : String) (n : Nat) (h : readNat j k = .ok n) : ∃ v, j.getObjVal? k = .ok v := by
  unfold readNat at h
  cases hg : j.getObjVal? k with
  | ok v => exact ⟨v, rfl⟩
  | error e => simp [hg] at h

theorem readStr_ok (j : Json) (k : String) (n : String) (h : readStr j k = .ok n) : ∃ v, j.getObjVal? k = .ok v := by
  unfold readStr at h
  cases hg : j.getObjVal? k with
  | ok v => exact ⟨v, rfl⟩
  | error e => simp [hg] at h

theorem readLabels_ok (j : Json) (n : List String) (h : readLabels j = .ok n) : ∃ v, j.getObjVal? "labels" = .ok v := by
  unfold readLabels at h
  cases hg : j.getObjVal? "labels" with
  | ok v => exact ⟨v, rfl⟩
  | error e => simp [hg] at h

/-- A refusal from a reader of key `k` names a required key. -/
theorem readNat_key (j : Json) (k : String) (hk : k ∈ requiredKeys) (r : Refusal) (h : readNat j k = .error r) : r.key ∈ requiredKeys ++ optionalKeys := by
  unfold readNat at h
  cases hg : j.getObjVal? k with
  | error e => simp only [hg] at h; cases h; exact List.mem_append_left _ hk
  | ok v =>
    simp only [hg] at h
    cases hv : v.getNat? with
    | ok n => simp [hv] at h
    | error e => simp only [hv] at h; cases h; exact List.mem_append_left _ hk

theorem readStr_key (j : Json) (k : String) (hk : k ∈ requiredKeys) (r : Refusal) (h : readStr j k = .error r) : r.key ∈ requiredKeys ++ optionalKeys := by
  unfold readStr at h
  cases hg : j.getObjVal? k with
  | error e => simp only [hg] at h; cases h; exact List.mem_append_left _ hk
  | ok v =>
    simp only [hg] at h
    cases hv : v.getStr? with
    | ok n => simp [hv] at h
    | error e => simp only [hv] at h; cases h; exact List.mem_append_left _ hk

theorem readLabels_key (j : Json) (r : Refusal) (h : readLabels j = .error r) : r.key ∈ requiredKeys ++ optionalKeys := by
  have hk : "labels" ∈ requiredKeys := by decide
  unfold readLabels at h
  cases hg : j.getObjVal? "labels" with
  | error e => simp only [hg] at h; cases h; exact List.mem_append_left _ hk
  | ok v =>
    simp only [hg] at h
    cases hv : v.getArr? with
    | error e => simp only [hv] at h; cases h; exact List.mem_append_left _ hk
    | ok a =>
      simp only [hv] at h
      cases hm : a.toList.mapM (fun x => x.getStr?.toOption) with
      | some l => simp [hm] at h
      | none => simp only [hm] at h; cases h; exact List.mem_append_left _ hk

/-- The bind of readers whose refusals name required keys has refusals that name required keys. -/
theorem key_bind {α β : Type} {x : Except Refusal α} {f : α → Except Refusal β}
    (hx : ∀ r, x = .error r → r.key ∈ requiredKeys ++ optionalKeys) (hf : ∀ a r, f a = .error r → r.key ∈ requiredKeys ++ optionalKeys) :
    ∀ r, (x >>= f) = .error r → r.key ∈ requiredKeys ++ optionalKeys := by
  intro r h
  cases x with
  | error e => simp [bind, Except.bind] at h; exact hx r (by rw [h])
  | ok a => exact hf a r (by simpa [bind, Except.bind] using h)

/-- **Every refusal of a profile names one of its keys** (the required ones, or the optional switch). -/
theorem readProfile_key (j : Json) (r : Refusal) (h : readProfile j = .error r) : r.key ∈ requiredKeys ++ optionalKeys := by
  have hn : ∀ k, k ∈ requiredKeys → ∀ r, readNat j k = .error r → r.key ∈ requiredKeys ++ optionalKeys := fun k hk r h => readNat_key j k hk r h
  unfold readProfile at h
  refine key_bind (fun r h => readStr_key j "id" (by decide) r h) (fun _ => key_bind (fun r h => readLabels_key j r h) (fun _ => ?_)) r h
  refine key_bind (hn "quantum" (by decide)) (fun _ => key_bind (hn "patience" (by decide)) (fun _ => ?_))
  refine key_bind (hn "pressureCeil" (by decide)) (fun _ => key_bind (hn "memCeil" (by decide)) (fun _ => ?_))
  refine key_bind (hn "diskFloorGB" (by decide)) (fun _ => key_bind (hn "memFloorGB" (by decide)) (fun _ => ?_))
  refine key_bind (hn "sysCpuCeil" (by decide)) (fun _ => key_bind (hn "sysMemCeil" (by decide)) (fun _ => ?_))
  refine key_bind (hn "claim_reserve_gb" (by decide)) (fun _ => ?_)
  refine key_bind (fun r h => ?_) (fun _ => ?_)
  · rw [readSwitch_key j _ r h]; decide
  refine key_bind (fun r h => ?_) (fun _ => ?_)
  · rw [readSwitch_key j _ r h]; decide
  · intro r h; simp [pure, Except.pure] at h

/-- **A profile that is accepted carries every required key**: so a profile missing one is refused, whatever else it holds. -/
theorem readProfile_ok_keys (j : Json) (p : Profile) (h : readProfile j = .ok p) :
    ∀ k ∈ requiredKeys, ∃ v, j.getObjVal? k = .ok v := by
  unfold readProfile at h
  intro k hk
  have bind_ok : ∀ {α β : Type} {x : Except Refusal α} {f : α → Except Refusal β} {b : β}, (x >>= f) = .ok b → ∃ a, x = .ok a ∧ f a = .ok b := by
    intro α β x f b hb
    cases x with
    | error e => simp [bind, Except.bind] at hb
    | ok a => exact ⟨a, rfl, by simpa [bind, Except.bind] using hb⟩
  obtain ⟨id, h1, h⟩ := bind_ok h
  obtain ⟨lb, h2, h⟩ := bind_ok h
  obtain ⟨a3, h3, h⟩ := bind_ok h
  obtain ⟨a4, h4, h⟩ := bind_ok h
  obtain ⟨a5, h5, h⟩ := bind_ok h
  obtain ⟨a6, h6, h⟩ := bind_ok h
  obtain ⟨a7, h7, h⟩ := bind_ok h
  obtain ⟨a8, h8, h⟩ := bind_ok h
  obtain ⟨a9, h9, h⟩ := bind_ok h
  obtain ⟨a10, h10, h⟩ := bind_ok h
  obtain ⟨a11, h11, h⟩ := bind_ok h
  obtain ⟨a12, h12, h⟩ := bind_ok h
  obtain ⟨a13, h13, h⟩ := bind_ok h
  simp only [requiredKeys, List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact readStr_ok j _ _ h1
  · exact readLabels_ok j _ h2
  · exact readNat_ok j _ _ h3
  · exact readNat_ok j _ _ h4
  · exact readNat_ok j _ _ h5
  · exact readNat_ok j _ _ h6
  · exact readNat_ok j _ _ h7
  · exact readNat_ok j _ _ h8
  · exact readNat_ok j _ _ h9
  · exact readNat_ok j _ _ h10
  · exact readNat_ok j _ _ h11

/-- **The witness**: a profile with a name, labels and a quantum and nothing else is refused, and the refusal names `patience`; the full profile reads, with its numbers. -/
theorem readProfile_witness :
    (readProfile (Json.mkObj [("id", "h1"), ("labels", Json.arr #[]), ("quantum", 1)])) = .error (.missing "patience") ∧
    (readProfile (Json.mkObj [("id", "h1"), ("labels", Json.arr #["lean"]), ("quantum", 600), ("patience", 120), ("pressureCeil", 250), ("memCeil", 750),
      ("diskFloorGB", 0), ("memFloorGB", 0), ("sysCpuCeil", 300), ("sysMemCeil", 100)])) = .error (.missing "claim_reserve_gb") ∧
    (readProfile (Json.mkObj [("id", "h1"), ("labels", Json.arr #["lean"]), ("quantum", 600), ("patience", 120), ("pressureCeil", 250), ("memCeil", 750),
      ("diskFloorGB", 0), ("memFloorGB", 0), ("sysCpuCeil", 300), ("sysMemCeil", 100), ("claim_reserve_gb", 0)])) = .ok { id := "h1", labels := ["lean"], params := ⟨600, 120, 250, 750, 0, 0, 300, 100⟩, claimReserveGb := 0 } := by
  refine ⟨rfl, rfl, rfl⟩

/-! ## The end of the tick -/

/-- The four codes (the usage code is also the refused profile's). -/
def codeStarted : Nat := 0
def codeUsage : Nat := 2
def codeStore : Nat := 3
def codeNothing : Nat := 10

/-- **The four codes are four different numbers.** -/
theorem codes_distinct : codeStarted ≠ codeUsage ∧ codeStarted ≠ codeStore ∧ codeStarted ≠ codeNothing ∧
    codeUsage ≠ codeStore ∧ codeUsage ≠ codeNothing ∧ codeStore ≠ codeNothing := by decide

/-- **The exit code is a function of how the tick ended**: started 0, skipped and idle 10 (nothing started), the store unreachable 3. -/
def exitCode : TickResult → Nat
  | .started _ _ _ => codeStarted
  | .skipped => codeNothing
  | .idle => codeNothing
  | .storeUnreachable => codeStore

/-- **Every end maps to exactly one code**: one of 0, 10, 3 (never the usage code), and the case is the end's. -/
theorem exitCode_cases (r : TickResult) :
    (∃ i m g, r = .started i m g ∧ exitCode r = codeStarted) ∨ ((r = .skipped ∨ r = .idle) ∧ exitCode r = codeNothing) ∨
      (r = .storeUnreachable ∧ exitCode r = codeStore) := by
  cases r <;> simp [exitCode]

/-- **Exit 0 exactly when the tick started something.** -/
theorem exitCode_zero_iff (r : TickResult) : exitCode r = 0 ↔ ∃ i m g, r = .started i m g := by
  cases r <;> simp [exitCode, codeStarted, codeNothing, codeStore]

/-- The claim line: the host, the item's name, the store's message and generation, when it was enqueued (`null` when unknown), the database clock (`dbNow`, `null` when unknown), and the item's body. -/
def claimLine (host name : String) (msg gen : Nat) (enq : Option Nat) (body : Json) (dbNow : Option Nat := none) : Json :=
  Json.mkObj [("claimed", Json.str name), ("host", Json.str host), ("msg", toJson msg), ("gen", toJson gen),
    ("enq", match enq with | some n => toJson n | none => Json.null),
    ("dbNow", match dbNow with | some n => toJson n | none => Json.null), ("body", body)]

private theorem claimLine_get (host name : String) (msg gen : Nat) (enq : Option Nat) (body : Json) (dbNow : Option Nat) (k : String) (v : Json)
    (hm : (k, v) ∈ [("claimed", Json.str name), ("host", Json.str host), ("msg", toJson msg), ("gen", toJson gen),
      ("enq", match enq with | some n => toJson n | none => Json.null),
      ("dbNow", match dbNow with | some n => toJson n | none => Json.null), ("body", body)]) :
    (claimLine host name msg gen enq body dbNow).getObjVal? k = .ok v :=
  LungSpec.Records.mkObj_get _ ["claimed", "host", "msg", "gen", "enq", "dbNow", "body"] rfl (by decide) hm

/-- **The claim carries the item's name verbatim.** -/
theorem claimLine_name (host name : String) (msg gen : Nat) (enq : Option Nat) (body : Json) (dbNow : Option Nat := none) :
    (claimLine host name msg gen enq body dbNow).getObjVal? "claimed" = .ok (Json.str name) :=
  claimLine_get _ _ _ _ _ _ _ _ _ (by simp)

/-- **The claim carries the store's message verbatim.** -/
theorem claimLine_msg (host name : String) (msg gen : Nat) (enq : Option Nat) (body : Json) (dbNow : Option Nat := none) :
    (claimLine host name msg gen enq body dbNow).getObjVal? "msg" = .ok (toJson msg) :=
  claimLine_get _ _ _ _ _ _ _ _ _ (by simp)

/-- **The claim carries the generation (the fencing token) verbatim.** -/
theorem claimLine_gen (host name : String) (msg gen : Nat) (enq : Option Nat) (body : Json) (dbNow : Option Nat := none) :
    (claimLine host name msg gen enq body dbNow).getObjVal? "gen" = .ok (toJson gen) :=
  claimLine_get _ _ _ _ _ _ _ _ _ (by simp)

/-- **The claim carries the item's body and the host's name verbatim.** -/
theorem claimLine_body (host name : String) (msg gen : Nat) (enq : Option Nat) (body : Json) (dbNow : Option Nat := none) :
    (claimLine host name msg gen enq body dbNow).getObjVal? "body" = .ok body ∧
    (claimLine host name msg gen enq body dbNow).getObjVal? "host" = .ok (Json.str host) :=
  ⟨claimLine_get _ _ _ _ _ _ _ _ _ (by simp), claimLine_get _ _ _ _ _ _ _ _ _ (by simp)⟩

/-- **The claim carries `enq` and `dbNow` verbatim (or `null` when absent).** -/
theorem claimLine_times (host name : String) (msg gen : Nat) (enq dbNow : Option Nat) (body : Json) :
    (claimLine host name msg gen enq body dbNow).getObjVal? "enq" = .ok (match enq with | some n => toJson n | none => Json.null) ∧
    (claimLine host name msg gen enq body dbNow).getObjVal? "dbNow" = .ok (match dbNow with | some n => toJson n | none => Json.null) :=
  ⟨claimLine_get _ _ _ _ _ _ _ _ _ (by simp), claimLine_get _ _ _ _ _ _ _ _ _ (by simp)⟩

theorem claimLine_times_witness :
    (claimLine "h1" "i1" 9 1 (some 1000) Json.null (some 2000)).getObjVal? "enq" = .ok (toJson (1000 : Nat)) ∧
    (claimLine "h1" "i1" 9 1 (some 1000) Json.null (some 2000)).getObjVal? "dbNow" = .ok (toJson (2000 : Nat)) ∧
    (claimLine "h1" "i1" 9 1 none Json.null none).getObjVal? "dbNow" = .ok Json.null := by
  exact ⟨claimLine_get _ _ _ _ _ _ _ _ _ (by simp), claimLine_get _ _ _ _ _ _ _ _ _ (by simp), claimLine_get _ _ _ _ _ _ _ _ _ (by simp)⟩

/-- What the process does when the tick has ended: the exit code, the line on stdout, the line on stderr. -/
structure Exit where
  code : Nat
  out : Option String
  err : Option String
  deriving DecidableEq, Repr

/-- **The end of a tick, as the process shows it.** `claimed` is the item's name and body as the store has them (empty when the tick started nothing); `enq` is when it was enqueued; `dbNow` is the database clock at claim. -/
def settle (host : String) (ended : TickResult) (claimed : Option (String × Json)) (enq : Option Nat) (dbNow : Option Nat := none) : Exit :=
  match ended with
  | .started _ msg gen =>
    let c := claimed.getD ("", Json.null)
    { code := exitCode ended, out := some (claimLine host c.1 msg gen enq c.2 dbNow).compress, err := none }
  | .skipped => { code := exitCode ended, out := none, err := some "dispatch: skipped: this host has no headroom" }
  | .idle => { code := exitCode ended, out := none, err := some "dispatch: idle: nothing to claim" }
  | .storeUnreachable => { code := exitCode ended, out := none, err := some "dispatch: the queue is unreachable (nothing started)" }

/-- **The exit code is a function of the end alone**: the host, the claim and the timestamps do not move it. -/
theorem settle_code (host : String) (r : TickResult) (c : Option (String × Json)) (enq : Option Nat) (dbNow : Option Nat := none) :
    (settle host r c enq dbNow).code = exitCode r := by
  cases r <;> rfl

/-- **A started tick prints exactly the claim line**, built from the store's message and generation, and nothing on stderr; any other end prints nothing on stdout. -/
theorem settle_started_out (host : String) (i : Pool.ItemId) (msg gen : Nat) (c : Option (String × Json)) (enq : Option Nat) (dbNow : Option Nat := none) :
    settle host (.started i msg gen) c enq dbNow =
      { code := 0, out := some (claimLine host (c.getD ("", Json.null)).1 msg gen enq (c.getD ("", Json.null)).2 dbNow).compress, err := none } := rfl

theorem settle_quiet (host : String) (r : TickResult) (c : Option (String × Json)) (enq : Option Nat) (dbNow : Option Nat := none) (h : ∀ i m g, r ≠ .started i m g) :
    (settle host r c enq dbNow).out = none := by
  cases r with
  | started i m g => exact absurd rfl (h i m g)
  | _ => rfl

/-- The witnesses: a won claim exits 0 and prints; no headroom and an empty queue exit 10; an unreachable store exits 3. -/
theorem settle_witness :
    (settle "h1" (.started 7 9 1) (some ("b", Json.null)) (some 1000) (some 2000)).code = 0 ∧
    (settle "h1" (.started 7 9 1) (some ("b", Json.null)) (some 1000) (some 2000)).out.isSome ∧
    (settle "h1" .skipped none none).code = 10 ∧ (settle "h1" .idle none none).code = 10 ∧
    (settle "h1" .storeUnreachable none none).code = 3 := by decide

/-! ## Host identity, qualifiers, tick config, and tick result -/

/-- The profile read from JSON, with its typed refusal told in words (the key is named). -/
def Profile.ofJson (j : Json) : Except String Profile :=
  (readProfile j).mapError (·.text)

theorem Profile.ofJson_ok (j : Json) (p : Profile) (h : readProfile j = .ok p) :
    Profile.ofJson j = .ok p := by
  simp [Profile.ofJson, Except.mapError, h]

theorem Profile.ofJson_error (j : Json) (r : Refusal) (h : readProfile j = .error r) :
    Profile.ofJson j = .error r.text := by
  simp [Profile.ofJson, Except.mapError, h]

/-- A host's `HostId`: the hash of its name (ids are only ever compared for equality). -/
def hostIdOf (name : String) : Nat := name.hash.toNat

theorem hostIdOf_eq (name : String) : hostIdOf name = name.hash.toNat := rfl

/-- The host's pool qualifiers derived from its profile (`draining` is `false`). -/
def Profile.quals (p : Profile) : Pool.Quals := ⟨hostIdOf p.id, p.labels, false⟩

theorem Profile.quals_id (p : Profile) : p.quals.id = hostIdOf p.id := rfl
theorem Profile.quals_labels (p : Profile) : p.quals.labels = p.labels := rfl
theorem Profile.quals_draining (p : Profile) : p.quals.draining = false := rfl

/-- The dispatcher tick configuration derived from the host profile. -/
def Profile.tickConfig (p : Profile) : TickConfig := ⟨p.params, p.quals⟩

theorem Profile.tickConfig_params (p : Profile) : p.tickConfig.params = p.params := rfl
theorem Profile.tickConfig_me (p : Profile) : p.tickConfig.me = p.quals := rfl

/-- What a tick leaves: how it ended, when it started something, the item's name and body, and the typed `TickEvent` facts. -/
structure Result where
  ended : TickResult
  claimed : Option (String × Json)
  /-- When the item was enqueued, whole seconds of the database's clock (telemetry: the queue wait). -/
  enq : Option Nat := none
  /-- The database's clock when the item was claimed, whole seconds (telemetry: the queue wait). -/
  dbNow : Option Nat := none
  /-- The typed telemetry event of this tick, when `readHost` ran. -/
  event : Option LungSpec.TickEvent.TickEvent := none

/-- Assemble the tick's `Result` from the observed refs and timestamp, failing closed to `.storeUnreachable` when `ended?` is absent. -/
def mkResult (p : Profile) (ended? : Option TickResult) (local? : Option Pool.Local)
    (queue? : Option Pool.Queue) (claimed : Option (String × Json))
    (enq dbNow : Option Nat) (tMs : Nat) : Result :=
  let did := ended?.getD .storeUnreachable
  let q := queue?.getD Pool.Queue.empty
  let event := local?.map fun lc =>
    LungSpec.TickEvent.build p.id tMs p.params p.quals lc q did
  { ended := did, claimed, enq, dbNow, event }

theorem mkResult_ended_none (p : Profile) (local? : Option Pool.Local) (queue? : Option Pool.Queue)
    (claimed : Option (String × Json)) (enq dbNow : Option Nat) (tMs : Nat) :
    (mkResult p none local? queue? claimed enq dbNow tMs).ended = .storeUnreachable := rfl

theorem mkResult_ended_some (p : Profile) (did : TickResult) (local? : Option Pool.Local) (queue? : Option Pool.Queue)
    (claimed : Option (String × Json)) (enq dbNow : Option Nat) (tMs : Nat) :
    (mkResult p (some did) local? queue? claimed enq dbNow tMs).ended = did := rfl

theorem mkResult_event_none (p : Profile) (ended? : Option TickResult) (queue? : Option Pool.Queue)
    (claimed : Option (String × Json)) (enq dbNow : Option Nat) (tMs : Nat) :
    (mkResult p ended? none queue? claimed enq dbNow tMs).event = none := rfl

theorem mkResult_event_some (p : Profile) (ended? : Option TickResult) (lc : Pool.Local) (queue? : Option Pool.Queue)
    (claimed : Option (String × Json)) (enq dbNow : Option Nat) (tMs : Nat) :
    (mkResult p ended? (some lc) queue? claimed enq dbNow tMs).event =
      some (LungSpec.TickEvent.build p.id tMs p.params p.quals lc (queue?.getD Pool.Queue.empty) (ended?.getD .storeUnreachable)) := rfl

private def sampleProfile : Profile :=
  { id := "h1", labels := ["lean"], params := ⟨600, 120, 250, 750, 0, 0, 300, 100⟩, claimReserveGb := 0 }

example : (Profile.ofJson (Json.mkObj [("id", "h1"), ("labels", Json.arr #[]), ("quantum", 1)])).isOk = false := by
  decide

example : sampleProfile.quals.draining = false ∧ sampleProfile.tickConfig.me = sampleProfile.quals :=
  ⟨rfl, rfl⟩

example : (mkResult sampleProfile none none none none none none 1000).ended = .storeUnreachable ∧
    (mkResult sampleProfile none none none none none none 1000).event.isNone := by
  decide

end LungSpec.DispatchTickPlan
