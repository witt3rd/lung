/-! # LungSpec.Attachments: fail-closed Scope-DAG visibility and content-addressed key validation (I-21, **unwired**)

Unwired specification module (branch by abstraction, decision 0081): imported by nothing in `impl/`.
Generic: names no host, project, person, network address, or forge.

Models visibility of content-addressed attachments over a Scope DAG:
1. **Content-addressed key validation (`ContentKey`, `isValidSha256`):**
   Every attachment is addressed by a 64-character lowercase SHA-256 hex digest. Malformed keys
   and payload digest mismatches fail closed (`invalidKey`, `digestMismatch`).
2. **Fail-closed Scope-DAG reachability (`ScopeDag`, `reachableScopes`):**
   A principal's granted scopes are filtered to enabled scopes in the DAG and expanded downward
   along `parent -> child` edges. Empty grants, disabled scopes, and unknown scopes yield no
   reachable scopes.
3. **Proved invariants (each conditional theorem paired with a non-vacuity witness):**
   * `empty_grants_see_nothing`: principals with no granted scopes see no attachments.
   * `disabled_scope_fails_closed`: disabled or undeclared scopes are never reachable or visible.
   * `invalid_key_refused`: attachments with invalid content-addressed keys are never visible or readable.
   * `digest_mismatch_refused`: reading an attachment whose payload digest differs fails closed.
   * `reachable_iff_downwardPath`: `reachableScopes` is sound and complete with respect to bounded
     enabled downward paths in the Scope DAG.
   * `visible_only_in_reachable_scopes`: principals see only attachments with valid keys in their
     reachable scopes.
   * `root_owner_inherits_down`: a principal granted a root (or ancestor) scope inherits downward
     visibility to all enabled descendant scopes.
   * `cross_scope_access_refused`: when no downward path exists from any granted scope to an
     attachment's scope (e.g. sibling or ancestor-only scopes), access is refused.
   * `readAttachment_ok_iff`: exact characterization of authorized, integrity-verified reads.
-/

namespace LungSpec.Attachments

private instance {ε α : Type} [DecidableEq ε] [DecidableEq α] : DecidableEq (Except ε α) := fun a b =>
  match a, b with
  | .error x, .error y => if h : x = y then isTrue (by rw [h]) else isFalse (by intro e; cases e; exact h rfl)
  | .ok x, .ok y => if h : x = y then isTrue (by rw [h]) else isFalse (by intro e; cases e; exact h rfl)
  | .error _, .ok _ => isFalse (by intro e; cases e)
  | .ok _, .error _ => isFalse (by intro e; cases e)

/-! ## Core Types & Content-Addressed Key Validation -/

/-- Identifier of a scope in the Scope DAG. -/
abbrev ScopeId := String

/-- Identifier of a principal requesting attachment visibility. -/
abbrev PrincipalId := String

/-- Lowercase ASCII hex digit (`0-9`, `a-f`). -/
def isLowerHexChar (c : Char) : Bool :=
  ('0' ≤ c && c ≤ '9') || ('a' ≤ c && c ≤ 'f')

/-- A valid SHA-256 digest is exactly 64 lowercase ASCII hex characters. -/
def isValidSha256 (s : String) : Bool :=
  s.toList.length == 64 && s.toList.all isLowerHexChar

/-- Content-addressed key for an attachment payload. -/
structure ContentKey where
  sha256 : String
  deriving DecidableEq, Repr

/-- Whether a `ContentKey` is a valid 64-character lowercase SHA-256 hex digest. -/
def ContentKey.valid (k : ContentKey) : Bool :=
  isValidSha256 k.sha256

/-- An attachment stored in a scope, addressed by its `ContentKey`. -/
structure Attachment where
  id        : String
  scopeId   : ScopeId
  key       : ContentKey
  mediaType : String
  deriving DecidableEq, Repr

/-- A principal with an explicit list of granted scopes. -/
structure Principal where
  id            : PrincipalId
  grantedScopes : List ScopeId
  deriving DecidableEq, Repr

/-- Directed edge in the Scope DAG from `parent` down to `child`. -/
structure ScopeEdge where
  parent : ScopeId
  child  : ScopeId
  deriving DecidableEq, Repr

/-- Scope DAG: enabled scopes and downward `parent -> child` edges. -/
structure ScopeDag where
  enabledScopes : List ScopeId
  edges         : List ScopeEdge
  deriving DecidableEq, Repr

/-- Typed fail-closed error returned on refused attachment access. -/
inductive VisibilityError where
  | invalidKey (sha256 : String)
  | scopeUnreachable (principal : PrincipalId) (scopeId : ScopeId)
  | digestMismatch (expected actual : String)
  deriving DecidableEq, Repr

/-! ## Scope-DAG Reachability & Visibility -/

/-- Whether `s` is declared and enabled in `dag`. -/
def ScopeDag.isEnabled (dag : ScopeDag) (s : ScopeId) : Bool :=
  dag.enabledScopes.contains s

/-- Direct enabled children of `s` in `dag`. -/
def childrenOf (dag : ScopeDag) (s : ScopeId) : List ScopeId :=
  (dag.edges.filter (fun e => e.parent == s && dag.isEnabled e.child)).map (·.child)

/-- Expand a frontier of scopes by one downward step along enabled edges. -/
def expandStep (dag : ScopeDag) (curr : List ScopeId) : List ScopeId :=
  curr ++ curr.flatMap (childrenOf dag)

/-- Expand a frontier `n` downward steps. -/
def expandN (dag : ScopeDag) : Nat → List ScopeId → List ScopeId
  | 0, curr => curr
  | n + 1, curr => expandN dag n (expandStep dag curr)

/-- All enabled scopes reachable downward from `roots` (bounded by `dag.enabledScopes.length` steps). -/
def reachableScopes (dag : ScopeDag) (roots : List ScopeId) : List ScopeId :=
  expandN dag dag.enabledScopes.length (roots.filter dag.isEnabled)

/-- Whether `p` can see `att` under `dag`: requires a valid content key and a reachable scope. -/
def canSee (dag : ScopeDag) (p : Principal) (att : Attachment) : Bool :=
  att.key.valid && (reachableScopes dag p.grantedScopes).contains att.scopeId

/-- Filter `atts` to only those visible to `p` under `dag`. -/
def visibleAttachments (dag : ScopeDag) (p : Principal) (atts : List Attachment) : List Attachment :=
  atts.filter (canSee dag p)

/-- Fail-closed attachment read: validates content key, Scope-DAG reachability, and payload digest. -/
def readAttachment (dag : ScopeDag) (p : Principal) (att : Attachment) (actualSha256 : String) :
    Except VisibilityError Attachment :=
  if !att.key.valid then
    .error (.invalidKey att.key.sha256)
  else if !(reachableScopes dag p.grantedScopes).contains att.scopeId then
    .error (.scopeUnreachable p.id att.scopeId)
  else if actualSha256 != att.key.sha256 then
    .error (.digestMismatch att.key.sha256 actualSha256)
  else
    .ok att

/-! ## Inductive Downward Path Relation -/

/-- `DownwardPath dag src dst k` holds iff there is a `k`-step downward path in `dag`
    from `src` to `dst` where every visited child scope is enabled. -/
inductive DownwardPath (dag : ScopeDag) : ScopeId → ScopeId → Nat → Prop where
  | refl (s : ScopeId) : DownwardPath dag s s 0
  | step {s mid dst : ScopeId} {k : Nat}
      (e : ScopeEdge) (he : e ∈ dag.edges)
      (hpar : e.parent = s) (hchild : e.child = mid)
      (hen : dag.isEnabled mid = true)
      (hrest : DownwardPath dag mid dst k) :
      DownwardPath dag s dst (k + 1)

theorem downwardPath_trans {dag : ScopeDag} {a b c : ScopeId} {k1 k2 : Nat}
    (h1 : DownwardPath dag a b k1) (h2 : DownwardPath dag b c k2) :
    DownwardPath dag a c (k1 + k2) := by
  induction h1 with
  | refl _ =>
    simpa [Nat.zero_add] using h2
  | @step s mid _ k e he hpar hchild hen _ ih =>
    have hsum : k + 1 + k2 = (k + k2) + 1 := by omega
    rw [hsum]
    exact DownwardPath.step e he hpar hchild hen (ih h2)

theorem downwardPath_dst_enabled {dag : ScopeDag} {src dst : ScopeId} {k : Nat}
    (hsrc : dag.isEnabled src = true) (hpath : DownwardPath dag src dst k) :
    dag.isEnabled dst = true := by
  induction hpath with
  | refl _ => exact hsrc
  | @step _ mid _ _ _ _ _ _ henMid _ ih => exact ih henMid

/-! ## Soundness & Completeness of `expandN` and `reachableScopes` -/

theorem mem_childrenOf_iff (dag : ScopeDag) (s c : ScopeId) :
    c ∈ childrenOf dag s ↔ ∃ e ∈ dag.edges, e.parent = s ∧ e.child = c ∧ dag.isEnabled c = true := by
  simp only [childrenOf, List.mem_map, List.mem_filter, Bool.and_eq_true, beq_iff_eq]
  constructor
  · rintro ⟨e, ⟨he, hp, hc⟩, rfl⟩
    exact ⟨e, he, hp, rfl, hc⟩
  · rintro ⟨e, he, hp, hc, hen⟩
    exact ⟨e, ⟨he, hp, hc ▸ hen⟩, hc⟩

theorem expandN_mem_iff (dag : ScopeDag) (n : Nat) (curr : List ScopeId) (x : ScopeId) :
    x ∈ expandN dag n curr ↔ ∃ y ∈ curr, ∃ k ≤ n, DownwardPath dag y x k := by
  induction n generalizing curr with
  | zero =>
    simp only [expandN, Nat.le_zero]
    constructor
    · intro hx
      exact ⟨x, hx, 0, rfl, .refl x⟩
    · rintro ⟨y, hy, k, rfl, hp⟩
      cases hp
      exact hy
  | succ n ih =>
    simp only [expandN]
    rw [ih (expandStep dag curr)]
    constructor
    · rintro ⟨z, hz, k, hk, hzx⟩
      simp only [expandStep, List.mem_append, List.mem_flatMap] at hz
      rcases hz with hz | ⟨y, hy, hzy⟩
      · exact ⟨z, hz, k, Nat.le_succ_of_le hk, hzx⟩
      · rw [mem_childrenOf_iff] at hzy
        rcases hzy with ⟨e, he, hpar, hchild, hen⟩
        have h1 : DownwardPath dag y z 1 := .step e he hpar hchild hen (.refl z)
        have htot : DownwardPath dag y x (1 + k) := downwardPath_trans h1 hzx
        exact ⟨y, hy, 1 + k, by omega, htot⟩
    · rintro ⟨y, hy, k, hk, hyx⟩
      cases hyx with
      | refl =>
        exact ⟨x, List.mem_append_left _ hy, 0, Nat.zero_le n, .refl x⟩
      | @step _ mid _ m e he hpar hchild hen hrest =>
        have hmem : mid ∈ expandStep dag curr := by
          apply List.mem_append_right
          rw [List.mem_flatMap]
          refine ⟨y, hy, ?_⟩
          rw [mem_childrenOf_iff]
          exact ⟨e, he, hpar, hchild, hen⟩
        exact ⟨mid, hmem, m, by omega, hrest⟩

/-- `reachableScopes` is sound and complete for bounded enabled downward paths from enabled roots. -/
theorem reachable_iff_downwardPath (dag : ScopeDag) (roots : List ScopeId) (x : ScopeId) :
    x ∈ reachableScopes dag roots ↔
      ∃ r ∈ roots, dag.isEnabled r = true ∧ ∃ k ≤ dag.enabledScopes.length, DownwardPath dag r x k := by
  unfold reachableScopes
  rw [expandN_mem_iff]
  simp only [List.mem_filter]
  constructor
  · rintro ⟨r, ⟨hr, hen⟩, k, hk, hpath⟩
    exact ⟨r, hr, hen, k, hk, hpath⟩
  · rintro ⟨r, hr, hen, k, hk, hpath⟩
    exact ⟨r, ⟨hr, hen⟩, k, hk, hpath⟩

/-! ## Core Security & Fail-Closed Theorems -/

/-- Empty granted scopes yield zero reachable scopes. -/
theorem reachable_empty (dag : ScopeDag) :
    reachableScopes dag [] = [] := by
  have h : ∀ n, expandN dag n [] = [] := by
    intro n
    induction n with
    | zero => rfl
    | succ n ih =>
      simp [expandN, expandStep, ih]
  unfold reachableScopes
  simp [h]

/-- Principals with no granted scopes see no attachments. -/
theorem empty_grants_see_nothing (dag : ScopeDag) (pid : PrincipalId) (atts : List Attachment) :
    visibleAttachments dag ⟨pid, []⟩ atts = [] := by
  have hc : ∀ att, canSee dag ⟨pid, []⟩ att = false := by
    intro att
    simp [canSee, reachable_empty]
  simp [visibleAttachments, hc]

/-- Every scope in `reachableScopes` is enabled in `dag`. -/
theorem reachable_all_enabled (dag : ScopeDag) (roots : List ScopeId) (x : ScopeId)
    (hx : x ∈ reachableScopes dag roots) :
    dag.isEnabled x = true := by
  rw [reachable_iff_downwardPath] at hx
  rcases hx with ⟨r, _, hen, _, _, hpath⟩
  exact downwardPath_dst_enabled hen hpath

/-- Disabled or undeclared scopes are never reachable and never visible (fail closed). -/
theorem disabled_scope_fails_closed (dag : ScopeDag) (p : Principal) (att : Attachment)
    (hdis : dag.isEnabled att.scopeId = false) :
    att.scopeId ∉ reachableScopes dag p.grantedScopes ∧ canSee dag p att = false := by
  have hnot : att.scopeId ∉ reachableScopes dag p.grantedScopes := by
    intro hmem
    have hen := reachable_all_enabled dag p.grantedScopes att.scopeId hmem
    rw [hdis] at hen
    cases hen
  refine ⟨hnot, ?_⟩
  simp [canSee, hnot]

/-- An attachment with an invalid content-addressed key is never visible and never readable. -/
theorem invalid_key_refused (dag : ScopeDag) (p : Principal) (att : Attachment) (actual : String)
    (hinv : att.key.valid = false) :
    canSee dag p att = false ∧
      readAttachment dag p att actual = .error (.invalidKey att.key.sha256) := by
  simp [canSee, readAttachment, hinv]

/-- Reading an attachment whose payload digest does not match its `ContentKey` fails closed. -/
theorem digest_mismatch_refused (dag : ScopeDag) (p : Principal) (att : Attachment) (actual : String)
    (hvalid : att.key.valid = true)
    (hreach : att.scopeId ∈ reachableScopes dag p.grantedScopes)
    (hneq : actual ≠ att.key.sha256) :
    readAttachment dag p att actual = .error (.digestMismatch att.key.sha256 actual) := by
  have hne : (actual != att.key.sha256) = true := bne_iff_ne.mpr hneq
  simp [readAttachment, hvalid, hreach, hne]

/-- Principals see only attachments with valid keys in their reachable scopes. -/
theorem visible_only_in_reachable_scopes (dag : ScopeDag) (p : Principal)
    (atts : List Attachment) (att : Attachment)
    (hvis : att ∈ visibleAttachments dag p atts) :
    att.key.valid = true ∧ att.scopeId ∈ reachableScopes dag p.grantedScopes := by
  simp only [visibleAttachments, List.mem_filter, canSee, Bool.and_eq_true] at hvis
  exact ⟨hvis.2.1, List.contains_iff_mem.mp hvis.2.2⟩

/-- Root owners inherit downward: a principal granted an enabled ancestor scope sees valid attachments
    in any descendant scope reachable within `dag.enabledScopes.length` steps. -/
theorem root_owner_inherits_down (dag : ScopeDag) (p : Principal) (att : Attachment)
    (r : ScopeId) (hr : r ∈ p.grantedScopes) (hen : dag.isEnabled r = true)
    (k : Nat) (hk : k ≤ dag.enabledScopes.length) (hpath : DownwardPath dag r att.scopeId k)
    (hvalid : att.key.valid = true) :
    canSee dag p att = true := by
  have hreach : att.scopeId ∈ reachableScopes dag p.grantedScopes := by
    rw [reachable_iff_downwardPath]
    exact ⟨r, hr, hen, k, hk, hpath⟩
  simp [canSee, hvalid, hreach]

/-- Cross-scope access refused: if no bounded downward path exists from any enabled granted scope
    of `p` to `att.scopeId`, then `canSee` is `false` and `readAttachment` fails closed. -/
theorem cross_scope_access_refused (dag : ScopeDag) (p : Principal) (att : Attachment)
    (actual : String)
    (hno : ¬ ∃ r ∈ p.grantedScopes, dag.isEnabled r = true ∧
      ∃ k ≤ dag.enabledScopes.length, DownwardPath dag r att.scopeId k) :
    canSee dag p att = false ∧ readAttachment dag p att actual ≠ .ok att := by
  have hnot : att.scopeId ∉ reachableScopes dag p.grantedScopes := by
    rw [reachable_iff_downwardPath]
    exact hno
  refine ⟨by simp [canSee, hnot], ?_⟩
  simp [readAttachment, hnot]
  split <;> simp

/-- Exact characterization of a successful `readAttachment` call. -/
theorem readAttachment_ok_iff (dag : ScopeDag) (p : Principal) (att : Attachment) (actual : String) :
    readAttachment dag p att actual = .ok att ↔
      att.key.valid = true ∧
      att.scopeId ∈ reachableScopes dag p.grantedScopes ∧
      actual = att.key.sha256 := by
  unfold readAttachment
  by_cases hv : att.key.valid = true
  · by_cases hmem : att.scopeId ∈ reachableScopes dag p.grantedScopes
    · by_cases heq : actual = att.key.sha256
      · simp [hv, hmem, heq]
      · have hne : (actual != att.key.sha256) = true := bne_iff_ne.mpr heq
        simp [hv, hmem, heq]
    · simp [hv, hmem]
  · have hvf : att.key.valid = false := by
      cases h0 : att.key.valid <;> simp_all
    simp [hvf]

/-! ## Non-Vacuity Witnesses -/

private def sampleSha1 : String :=
  "0123456789abcdef0123456789abcdef0123456789abcdef0123456789abcdef"

private def sampleSha2 : String :=
  "fedcba9876543210fedcba9876543210fedcba9876543210fedcba9876543210"

private def sampleBadSha : String :=
  "0123456789abcdef"

private def sampleDag : ScopeDag :=
  { enabledScopes := ["root", "branch-a", "branch-b", "leaf-a1"]
    edges :=
      [ ⟨"root", "branch-a"⟩
      , ⟨"root", "branch-b"⟩
      , ⟨"branch-a", "leaf-a1"⟩
      , ⟨"branch-a", "disabled-leaf"⟩
      ] }

private def rootOwner : Principal := ⟨"owner-1", ["root"]⟩
private def branchAOwner : Principal := ⟨"owner-a", ["branch-a"]⟩
private def branchBOwner : Principal := ⟨"owner-b", ["branch-b"]⟩
private def ungranted : Principal := ⟨"anon", []⟩

private def attRoot : Attachment := ⟨"att-root", "root", ⟨sampleSha1⟩, "text/plain"⟩
private def attLeafA1 : Attachment := ⟨"att-a1", "leaf-a1", ⟨sampleSha2⟩, "application/json"⟩
private def attBranchB : Attachment := ⟨"att-b", "branch-b", ⟨sampleSha1⟩, "text/plain"⟩
private def attDisabled : Attachment := ⟨"att-dis", "disabled-leaf", ⟨sampleSha1⟩, "text/plain"⟩
private def attBadKey : Attachment := ⟨"att-bad", "leaf-a1", ⟨sampleBadSha⟩, "text/plain"⟩

private def allSampleAtts : List Attachment :=
  [attRoot, attLeafA1, attBranchB, attDisabled, attBadKey]

/-- Witness: valid 64-char lowercase hex key passes `ContentKey.valid`; short key fails. -/
example : (ContentKey.mk sampleSha1).valid = true ∧ (ContentKey.mk sampleBadSha).valid = false := by
  decide +kernel

/-- Witness (`empty_grants_see_nothing`): principal with no grants sees nothing. -/
example : visibleAttachments sampleDag ungranted allSampleAtts = [] := by
  decide +kernel

/-- Witness (`root_owner_inherits_down`): root owner sees `root`, `leaf-a1`, and `branch-b`,
    but never `disabled-leaf` or `attBadKey`. -/
example : visibleAttachments sampleDag rootOwner allSampleAtts = [attRoot, attLeafA1, attBranchB] := by
  decide +kernel

/-- Witness (`cross_scope_access_refused` & no upward leakage): `branch-a` owner sees `leaf-a1`,
    but is refused `root` (upward) and `branch-b` (sibling cross-scope). -/
example : visibleAttachments sampleDag branchAOwner allSampleAtts = [attLeafA1] ∧
    canSee sampleDag branchAOwner attRoot = false ∧
    canSee sampleDag branchAOwner attBranchB = false ∧
    canSee sampleDag branchBOwner attLeafA1 = false := by
  decide +kernel

/-- Witness (`disabled_scope_fails_closed`): attachment in a disabled child scope is refused even to root owner. -/
example : sampleDag.isEnabled "disabled-leaf" = false ∧
    canSee sampleDag rootOwner attDisabled = false ∧
    readAttachment sampleDag rootOwner attDisabled sampleSha1 = .error (.scopeUnreachable "owner-1" "disabled-leaf") := by
  decide +kernel

/-- Witness (`invalid_key_refused`): attachment with invalid key is refused even in a reachable scope. -/
example : canSee sampleDag branchAOwner attBadKey = false ∧
    readAttachment sampleDag branchAOwner attBadKey sampleBadSha = .error (.invalidKey sampleBadSha) := by
  decide +kernel

/-- Witness (`digest_mismatch_refused` & `readAttachment_ok_iff`): matching digest succeeds; tampered digest fails closed. -/
example : readAttachment sampleDag branchAOwner attLeafA1 sampleSha2 = .ok attLeafA1 ∧
    readAttachment sampleDag branchAOwner attLeafA1 sampleSha1 = .error (.digestMismatch sampleSha2 sampleSha1) := by
  decide +kernel

end LungSpec.Attachments
