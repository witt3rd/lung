import LeanJson.Compat
/-! # LungSpec.CachePort: content-addressed remote build artifact cache port (I-15 S3, **unwired**)

Unwired specification module: imported by nothing in `impl/` (branch by abstraction, decision 0081).

Specifies the pure contract between the build/prep harness and a content-addressed remote
artifact cache (object store):
* **Addressing (`CacheKey`)**: every cached artifact is addressed by `(scope, digest)` where
  `scope` isolates a project/toolchain namespace and `digest` is the content digest of the
  payload. Empty scopes or digests are refused fail-closed (`.invalidKey`).
* **Fail-closed error taxonomy (`CacheErr`)**: `.invalidKey`, `.digestMismatch`, `.unreachable`,
  and `.unauthorized` (e.g., read-only worker credential attempting a `put`).
* **Port contract (`CachePort m`)**: `get`, `put`, and `existsKey`.
* **Pure reference model (`MemCache`, `memPort`)**: models reachability, read-only scopes,
  content-digest verification on both `put` and `get`, idempotent `put`, and a `memTamper`
  fault model.
* **Proved theorems (each with non-vacuity witnesses)**:
  * `read_after_put_stored`: a fresh `.stored` `put` is immediately readable by `get` with
    the exact payload.
  * `read_after_put`: any successful `put` is readable by `get` with a payload matching
    `key.digest`.
  * `put_refuses_digest_mismatch`: a payload whose digest does not match `key.digest` is
    refused with `.digestMismatch` and mutates nothing.
  * `tamper_refused`: corrupting stored bytes so their digest differs from `key.digest`
    causes `get` to fail closed with `.digestMismatch`.
  * `put_preserves_other_keys`: putting `key₁` does not alter `get` for any `key₂ ≠ key₁`.
  * `fail_closed_unreachable`: when `reachable = false`, `get`, `put`, and `existsKey` all
    return `.error (.unreachable ...)`.
  * `read_only_refuses_put`: a read-only cache refuses `put` with `.unauthorized`.
  * `put_idempotent`: putting the same `(key, payload)` a second time returns `.alreadyPresent`
    and leaves `MemCache` unchanged.

Generic: no machine, network address, project, vendor, cloud provider, or person is named. -/

namespace LungSpec.CachePort

open LeanJson.Compat

/-! ## Types, Keys, and Error Taxonomy -/

/-- Content digest of a cached build artifact. -/
structure Digest where
  val : String
  deriving DecidableEq, Repr

/-- Content-addressed key: a non-empty `scope` and a non-empty content `digest`. -/
structure CacheKey where
  scope  : String
  digest : Digest
  deriving DecidableEq, Repr

/-- A `CacheKey` is valid when both `scope` and `digest.val` are non-empty. -/
def CacheKey.valid (k : CacheKey) : Bool :=
  !k.scope.isEmpty && !k.digest.val.isEmpty

/-- Typed fail-closed error taxonomy for `CachePort` operations. -/
inductive CacheErr where
  | invalidKey (detail : String)
  | digestMismatch (expected actual : Digest)
  | unreachable (detail : String)
  | unauthorized (scope : String)
  deriving DecidableEq, Repr

instance {ε α : Type} [DecidableEq ε] [DecidableEq α] : DecidableEq (Except ε α) := fun a b =>
  match a, b with
  | .error x, .error y => if h : x = y then isTrue (by rw [h]) else isFalse (by intro e; cases e; exact h rfl)
  | .ok x, .ok y => if h : x = y then isTrue (by rw [h]) else isFalse (by intro e; cases e; exact h rfl)
  | .error _, .ok _ => isFalse (by intro e; cases e)
  | .ok _, .error _ => isFalse (by intro e; cases e)

/-- Outcome of a successful `put` operation. -/
inductive PutStatus where
  | stored
  | alreadyPresent
  deriving DecidableEq, Repr

/-- Encode a `CacheKey` as JSON for object-store boundary adapters. -/
def CacheKey.toJson (k : CacheKey) : Json :=
  Json.mkObj
    [ ("scope", Json.str k.scope)
    , ("digest", Json.str k.digest.val) ]

/-- Encode a `PutStatus` as JSON. -/
def PutStatus.toJson : PutStatus → Json
  | .stored => Json.str "stored"
  | .alreadyPresent => Json.str "already_present"

/-! ## Port Contract -/

/-- Abstract port contract for a content-addressed remote artifact cache. -/
structure CachePort (m : Type → Type) where
  get       : CacheKey → m (Except CacheErr (Option (List UInt8)))
  put       : CacheKey → List UInt8 → m (Except CacheErr PutStatus)
  existsKey : CacheKey → m (Except CacheErr Bool)

/-! ## Pure Reference Model (`MemCache`) -/

/-- Pure in-memory reference model of a content-addressed remote cache. -/
structure MemCache where
  reachable : Bool := true
  readOnly  : Bool := false
  entries   : List (CacheKey × List UInt8) := []
  deriving DecidableEq, Repr

/-- Pure `get`: checks reachability, key validity, and verifies the stored payload's digest. -/
def memGet (hashFn : List UInt8 → Digest) (c : MemCache) (key : CacheKey) :
    Except CacheErr (Option (List UInt8)) :=
  if !c.reachable then
    .error (.unreachable "cache store unreachable")
  else if !key.valid then
    .error (.invalidKey "empty scope or digest")
  else
    match c.entries.find? (fun e => e.1 == key) with
    | none => .ok none
    | some (_, bytes) =>
      let actual := hashFn bytes
      if actual == key.digest then
        .ok (some bytes)
      else
        .error (.digestMismatch key.digest actual)

/-- Pure `put`: checks reachability, key validity, payload digest, and write authorization.
Content-addressed `put` is idempotent: if `key` is already stored with a valid digest,
returns `.alreadyPresent` without modifying `c`. -/
def memPut (hashFn : List UInt8 → Digest) (c : MemCache) (key : CacheKey) (payload : List UInt8) :
    Except CacheErr (PutStatus × MemCache) :=
  if !c.reachable then
    .error (.unreachable "cache store unreachable")
  else if !key.valid then
    .error (.invalidKey "empty scope or digest")
  else
    let actual := hashFn payload
    if actual != key.digest then
      .error (.digestMismatch key.digest actual)
    else if c.readOnly then
      .error (.unauthorized key.scope)
    else
      match c.entries.find? (fun e => e.1 == key) with
      | some (_, existing) =>
        let existingDigest := hashFn existing
        if existingDigest == key.digest then
          .ok (.alreadyPresent, c)
        else
          .error (.digestMismatch key.digest existingDigest)
      | none =>
        .ok (.stored, { c with entries := (key, payload) :: c.entries })

/-- Pure `existsKey`: checks reachability and key validity, then reports presence. -/
def memExists (c : MemCache) (key : CacheKey) : Except CacheErr Bool :=
  if !c.reachable then
    .error (.unreachable "cache store unreachable")
  else if !key.valid then
    .error (.invalidKey "empty scope or digest")
  else
    .ok (c.entries.find? (fun e => e.1 == key)).isSome

/-- Fault model: replace the stored bytes for `key` with `corrupt` (simulating storage tampering). -/
def memTamper (c : MemCache) (key : CacheKey) (corrupt : List UInt8) : MemCache :=
  let entries' := c.entries.map (fun e => if e.1 == key then (e.1, corrupt) else e)
  { c with entries := entries' }

/-- In-memory `CachePort` instance over `StateM MemCache`. -/
def memPort (hashFn : List UInt8 → Digest) : CachePort (StateM MemCache) where
  get key := do pure (memGet hashFn (← get) key)
  put key payload := do
    let c ← get
    match memPut hashFn c key payload with
    | .error e => pure (.error e)
    | .ok (st, c') => set c'; pure (.ok st)
  existsKey key := do pure (memExists (← get) key)

/-! ## Proved Theorems -/

private theorem memPut_ok_inv {hashFn : List UInt8 → Digest} {c c' : MemCache}
    {key : CacheKey} {payload : List UInt8} {st : PutStatus}
    (h : memPut hashFn c key payload = .ok (st, c')) :
    c.reachable = true ∧
    key.valid = true ∧
    hashFn payload = key.digest ∧
    c.readOnly = false ∧
    c'.reachable = true ∧
    c'.readOnly = false ∧
    ((st = .stored ∧ c.entries.find? (fun e => e.1 == key) = none ∧
        c' = { c with entries := (key, payload) :: c.entries }) ∨
     (st = .alreadyPresent ∧ c' = c ∧
        ∃ k0 existing, c.entries.find? (fun e => e.1 == key) = some (k0, existing) ∧
          hashFn existing = key.digest)) := by
  unfold memPut at h
  cases hr : c.reachable with
  | false => simp [hr] at h
  | true =>
    cases hv : key.valid with
    | false => simp [hr, hv] at h
    | true =>
      simp only [hr, hv, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at h
      by_cases hdig : (hashFn payload != key.digest) = true
      · simp [hdig] at h
      · have hdigEq : hashFn payload = key.digest := by
          simpa [bne] using Bool.eq_false_iff.mpr hdig
        simp only [hdig, Bool.false_eq_true, ↓reduceIte] at h
        cases hro : c.readOnly with
        | true => simp [hro] at h
        | false =>
          simp only [hro, Bool.false_eq_true, ↓reduceIte] at h
          cases hf : c.entries.find? (fun e => e.1 == key) with
          | none =>
            rw [hf] at h
            simp only [Except.ok.injEq, Prod.mk.injEq] at h
            rcases h with ⟨hst, hc'⟩
            subst hst; subst hc'
            exact ⟨rfl, rfl, hdigEq, rfl, rfl, rfl, Or.inl ⟨rfl, rfl, rfl⟩⟩
          | some p =>
            obtain ⟨k0, existing⟩ := p
            rw [hf] at h
            dsimp only at h
            by_cases hex : (hashFn existing == key.digest) = true
            · simp only [hex, ↓reduceIte, Except.ok.injEq, Prod.mk.injEq] at h
              rcases h with ⟨hst, hc'⟩
              subst hst; subst hc'
              exact ⟨rfl, rfl, hdigEq, rfl, hr, hro,
                Or.inr ⟨rfl, rfl, k0, existing, rfl, beq_iff_eq.mp hex⟩⟩
            · simp [hex] at h

/-- **Read after fresh put**: a `.stored` `put` is immediately readable by `get` with the exact payload. -/
theorem read_after_put_stored (hashFn : List UInt8 → Digest) (c c' : MemCache)
    (key : CacheKey) (payload : List UInt8)
    (hput : memPut hashFn c key payload = .ok (.stored, c')) :
    memGet hashFn c' key = .ok (some payload) := by
  obtain ⟨hrt, hvt, hdigEq, _, _, _, hcase⟩ := memPut_ok_inv hput
  rcases hcase with ⟨_, _, rfl⟩ | ⟨habs, _⟩
  · simp [memGet, hrt, hvt, List.find?, hdigEq]
  · cases habs

/-- **Read after put**: any successful `put` makes `get` return `some v` with `hashFn v = key.digest`. -/
theorem read_after_put (hashFn : List UInt8 → Digest) (c c' : MemCache)
    (key : CacheKey) (payload : List UInt8) (st : PutStatus)
    (hput : memPut hashFn c key payload = .ok (st, c')) :
    ∃ v, memGet hashFn c' key = .ok (some v) ∧ hashFn v = key.digest := by
  obtain ⟨hrt, hvt, hdigEq, _, _, _, hcase⟩ := memPut_ok_inv hput
  rcases hcase with ⟨rfl, _, rfl⟩ | ⟨rfl, rfl, k0, existing, hf, hex⟩
  · exact ⟨payload, by simp [memGet, hrt, hvt, List.find?, hdigEq], hdigEq⟩
  · exact ⟨existing, by simp [memGet, hrt, hvt, hf, hex], hex⟩

/-- **Digest mismatch refused on put**: if `hashFn payload ≠ key.digest`, `put` fails closed with
`.digestMismatch` and mutates nothing. -/
theorem put_refuses_digest_mismatch (hashFn : List UInt8 → Digest) (c : MemCache)
    (key : CacheKey) (payload : List UInt8)
    (hreach : c.reachable = true) (hvalid : key.valid = true)
    (hne : hashFn payload ≠ key.digest) :
    memPut hashFn c key payload = .error (.digestMismatch key.digest (hashFn payload)) := by
  have hbne : (hashFn payload != key.digest) = true := bne_iff_ne.mpr hne
  simp [memPut, hreach, hvalid, hbne]

/-- **Tamper refused on get**: if the stored entry for `key` has `hashFn corrupt ≠ key.digest`,
`get` fails closed with `.digestMismatch`. -/
theorem tamper_refused (hashFn : List UInt8 → Digest) (c : MemCache)
    (key : CacheKey) (corrupt : List UInt8) (k0 : CacheKey)
    (hreach : c.reachable = true) (hvalid : key.valid = true)
    (hfind : c.entries.find? (fun e => e.1 == key) = some (k0, corrupt))
    (hne : hashFn corrupt ≠ key.digest) :
    memGet hashFn c key = .error (.digestMismatch key.digest (hashFn corrupt)) := by
  have hbeq : (hashFn corrupt == key.digest) = false := beq_false_of_ne hne
  simp [memGet, hreach, hvalid, hfind, hbeq]

/-- **Key isolation**: a successful `put` at `key₁` does not change `get` for any `key₂ ≠ key₁`. -/
theorem put_preserves_other_keys (hashFn : List UInt8 → Digest) (c c' : MemCache)
    (key₁ key₂ : CacheKey) (payload : List UInt8) (st : PutStatus)
    (hne : key₁ ≠ key₂)
    (hput : memPut hashFn c key₁ payload = .ok (st, c')) :
    memGet hashFn c' key₂ = memGet hashFn c key₂ := by
  obtain ⟨hrt, _, _, _, _, _, hcase⟩ := memPut_ok_inv hput
  rcases hcase with ⟨_, _, rfl⟩ | ⟨_, rfl, _⟩
  · have hbeq : (key₁ == key₂) = false := beq_false_of_ne hne
    simp [memGet, hrt, List.find?, hbeq]
  · rfl

/-- **Fail-closed on unreachable**: `get`, `put`, and `existsKey` all return `.error (.unreachable ...)`
when `c.reachable = false`. -/
theorem fail_closed_unreachable (hashFn : List UInt8 → Digest) (c : MemCache)
    (key : CacheKey) (payload : List UInt8) (h : c.reachable = false) :
    memGet hashFn c key = .error (.unreachable "cache store unreachable") ∧
    memPut hashFn c key payload = .error (.unreachable "cache store unreachable") ∧
    memExists c key = .error (.unreachable "cache store unreachable") := by
  refine ⟨?_, ?_, ?_⟩ <;> simp [memGet, memPut, memExists, h]

/-- **Read-only enforcement**: a read-only cache refuses `put` with `.unauthorized`. -/
theorem read_only_refuses_put (hashFn : List UInt8 → Digest) (c : MemCache)
    (key : CacheKey) (payload : List UInt8)
    (hreach : c.reachable = true) (hvalid : key.valid = true)
    (hdig : hashFn payload = key.digest) (hro : c.readOnly = true) :
    memPut hashFn c key payload = .error (.unauthorized key.scope) := by
  have hbne : (hashFn payload != key.digest) = false := by simp [hdig, bne]
  simp [memPut, hreach, hvalid, hbne, hro]

/-- **Put idempotency**: putting a valid `(key, payload)` twice yields `.alreadyPresent` on the
second put and leaves `MemCache` unchanged. -/
theorem put_idempotent (hashFn : List UInt8 → Digest) (c c' : MemCache)
    (key : CacheKey) (payload : List UInt8) (st : PutStatus)
    (hput : memPut hashFn c key payload = .ok (st, c')) :
    memPut hashFn c' key payload = .ok (.alreadyPresent, c') := by
  obtain ⟨hrt, hvt, hdigEq, hro, hrt', hro', hcase⟩ := memPut_ok_inv hput
  have hbne : (hashFn payload != key.digest) = false := by simp [hdigEq, bne]
  rcases hcase with ⟨_, _, rfl⟩ | ⟨_, rfl, k0, existing, hf, hex⟩
  · simp [memPut, hrt, hvt, hro, List.find?, hdigEq]
  · simp [memPut, hrt', hvt, hbne, hro', hf, hex]

/-! ## Non-Vacuity Witnesses -/

private def toyHash (bs : List UInt8) : Digest :=
  ⟨"sum:" ++ toString (bs.foldl (fun acc b => acc + b.toNat) 0)⟩

private def sampleKey : CacheKey :=
  { scope := "proj-a/lean-4.35", digest := toyHash [1, 2, 3] }

private def otherKey : CacheKey :=
  { scope := "proj-a/lean-4.35", digest := toyHash [4, 5, 6] }

private def emptyCache : MemCache := {}

-- Witness: read_after_put_stored succeeds on a fresh put.
example :
    (match memPut toyHash emptyCache sampleKey [1, 2, 3] with
     | .ok (.stored, c') => memGet toyHash c' sampleKey
     | _ => .error (.unreachable "bad")) = .ok (some [1, 2, 3]) := by decide

-- Witness: put_idempotent returns .alreadyPresent on the second put.
example :
    (match memPut toyHash emptyCache sampleKey [1, 2, 3] with
     | .ok (.stored, c') =>
       match memPut toyHash c' sampleKey [1, 2, 3] with
       | .ok (st, _) => some st
       | .error _ => none
     | _ => none) = some .alreadyPresent := by decide

-- Witness: put_refuses_digest_mismatch refuses mismatched payload.
example :
    memPut toyHash emptyCache sampleKey [9, 9, 9] =
      .error (.digestMismatch (toyHash [1, 2, 3]) (toyHash [9, 9, 9])) := by decide

-- Witness: tamper_refused detects corrupted bytes via memTamper.
example :
    (match memPut toyHash emptyCache sampleKey [1, 2, 3] with
     | .ok (.stored, c') => memGet toyHash (memTamper c' sampleKey [9, 9, 9]) sampleKey
     | _ => .ok none) =
      .error (.digestMismatch (toyHash [1, 2, 3]) (toyHash [9, 9, 9])) := by decide

-- Witness: put_preserves_other_keys leaves otherKey untouched (miss).
example :
    (match memPut toyHash emptyCache sampleKey [1, 2, 3] with
     | .ok (.stored, c') => memGet toyHash c' otherKey
     | _ => .error (.unreachable "bad")) = .ok none := by decide

-- Witness: fail_closed_unreachable refuses get, put, and existsKey.
example :
    let down : MemCache := { reachable := false }
    memGet toyHash down sampleKey = .error (.unreachable "cache store unreachable") ∧
    memPut toyHash down sampleKey [1, 2, 3] = .error (.unreachable "cache store unreachable") ∧
    memExists down sampleKey = .error (.unreachable "cache store unreachable") := by decide

-- Witness: read_only_refuses_put refuses write with .unauthorized.
example :
    memPut toyHash { readOnly := true } sampleKey [1, 2, 3] =
      .error (.unauthorized "proj-a/lean-4.35") := by decide

end LungSpec.CachePort
