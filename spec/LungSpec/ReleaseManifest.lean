import LeanJson.Compat
/-! # LungSpec.ReleaseManifest: `.lung/MANIFEST.sha256`, `VERSION`, and platform digest/size verification (I-21, **unwired**)

Pure specification for `.lung/` release manifest verification (`docs/studies/vendoring-lung/README.md` §2.1, §2.3, §6 item 2;
`docs/framework/04-roadmap.md` Gap 11).

Unwired spec module (branch by abstraction, decision 0081): imported by nothing in `impl/`.
Generic: names no host, project, person, network address, or forge.

## Covered surfaces
1. **`VERSION` SemVer validation (`SemVer`):**
   Strict `MAJOR.MINOR.PATCH` parsing and rendering (no leading `v`, no leading zeros on multi-digit components,
   fail-closed on empty or malformed strings).
2. **`MANIFEST.sha256` line grammar (`Entry`, `Manifest`):**
   One line per artifact: `<sha256> <bytes> <platform> <path>`, with strict decoding:
   - `sha256`: exactly 64 lowercase ASCII hex digits (`0-9`, `a-f`),
   - `bytes`: strictly positive decimal natural number (`bytes > 0`),
   - `platform`: non-empty platform triple (`[A-Za-z0-9_-]+`, no whitespace or slashes),
   - `path`: safe relative path (non-empty, not absolute, no `..` or `.` segments, no empty `//` segments, no whitespace),
   - `noDuplicateKeys`: no duplicate `(platform, path)` pairs across the manifest.
3. **Platform filtering & `sha256sum -c` projection (`forPlatform`, `sha256CheckLines`):**
   Filters entries to the host's platform triple and formats `<sha256>  <path>` lines.
4. **Completeness (`complete`):**
   Every required binary in `requiredBins` appears **exactly once** for every platform listed in the manifest.
5. **Fail-closed digest/size verification (`verifyEntry`, `verifyPlatform`):**
   Refuses unsupported/empty platform, missing artifact, SHA-256 digest mismatch, and byte-size mismatch.

Every conditional theorem has a concrete non-vacuity `example` witness beside it.
-/

namespace LungSpec.ReleaseManifest

open LeanJson.Compat

private instance {ε α : Type} [DecidableEq ε] [DecidableEq α] : DecidableEq (Except ε α) := fun a b =>
  match a, b with
  | .error x, .error y => if h : x = y then isTrue (by rw [h]) else isFalse (by intro e; cases e; exact h rfl)
  | .ok x, .ok y => if h : x = y then isTrue (by rw [h]) else isFalse (by intro e; cases e; exact h rfl)
  | .error _, .ok _ => isFalse (by intro e; cases e)
  | .ok _, .error _ => isFalse (by intro e; cases e)

/-! ## Pure `List Char` splitting and character validators -/

private def splitCharAux (sep : Char) (cur : List Char) : List Char → List String
  | [] => [String.ofList cur.reverse]
  | c :: cs =>
    if c == sep then
      String.ofList cur.reverse :: splitCharAux sep [] cs
    else
      splitCharAux sep (c :: cur) cs

/-- Total, kernel-reducible string split on a single separator character. -/
def splitChar (sep : Char) (s : String) : List String :=
  splitCharAux sep [] s.toList

/-- Strip a single trailing `'\n'` if present. -/
def stripTrailingNewline (s : String) : String :=
  match s.toList.reverse with
  | '\n' :: revRest => String.ofList revRest.reverse
  | _ => s

/-- Lowercase ASCII hex digit (`0-9`, `a-f`), matching `sha256sum` output. -/
def isLowerHexChar (c : Char) : Bool :=
  ('0' ≤ c && c ≤ '9') || ('a' ≤ c && c ≤ 'f')

/-- ASCII decimal digit (`0-9`). -/
def isDigitChar (c : Char) : Bool :=
  '0' ≤ c && c ≤ '9'

/-- Valid SHA-256 hex digest: exactly 64 lowercase hex characters. -/
def isValidSha256 (s : String) : Bool :=
  s.toList.length == 64 && s.toList.all isLowerHexChar

/-- Valid ASCII decimal representation of a natural number without leading zeros (except `"0"`). -/
def isCanonicalNatStr (s : String) : Bool :=
  match s.toList with
  | [] => false
  | ['0'] => true
  | '0' :: _ => false
  | cs => cs.all isDigitChar

/-- Parse a canonical decimal `Nat` string (`isCanonicalNatStr`). -/
def parseCanonicalNat? (s : String) : Option Nat :=
  if isCanonicalNatStr s then
    some (s.toList.foldl (fun acc c => acc * 10 + (c.toNat - '0'.toNat)) 0)
  else
    none

/-- Valid platform triple character: ASCII alphanumeric, `-`, or `_`. -/
def isPlatformChar (c : Char) : Bool :=
  ('a' ≤ c && c ≤ 'z') || ('A' ≤ c && c ≤ 'Z') || ('0' ≤ c && c ≤ '9') || c == '-' || c == '_'

/-- Valid platform triple (e.g. `x86_64-linux-gnu`, `aarch64-linux-gnu`): non-empty, safe chars only. -/
def isValidPlatform (s : String) : Bool :=
  !s.isEmpty && s.toList.all isPlatformChar

/-- Safe path segment: non-empty, not `.` or `..`, no whitespace, NUL, or backslash. -/
def isSafePathSegment (seg : String) : Bool :=
  !seg.isEmpty && seg != "." && seg != ".." &&
  seg.toList.all (fun c => c != ' ' && c != '\t' && c != '\n' && c != '\r' && c != '\\' && c.toNat != 0)

/-- Safe relative artifact path: non-empty, not starting with `/`, all `/`-segments satisfy `isSafePathSegment`. -/
def isSafePath (p : String) : Bool :=
  match p.toList with
  | [] => false
  | '/' :: _ => false
  | _ => (splitChar '/' p).all isSafePathSegment

/-! ## `VERSION` SemVer validation -/

/-- Semantic version `MAJOR.MINOR.PATCH` stored in `.lung/VERSION`. -/
structure SemVer where
  major : Nat
  minor : Nat
  patch : Nat
  deriving DecidableEq, Repr

/-- Render `SemVer` as `"MAJOR.MINOR.PATCH"`. -/
def SemVer.render (v : SemVer) : String :=
  s!"{v.major}.{v.minor}.{v.patch}"

/-- Parse a strict `MAJOR.MINOR.PATCH` string (no leading `v`, no leading zeros, no trailing text). -/
def SemVer.parse? (s : String) : Option SemVer :=
  match splitChar '.' (stripTrailingNewline s) with
  | [majS, minS, patS] =>
    match parseCanonicalNat? majS, parseCanonicalNat? minS, parseCanonicalNat? patS with
    | some major, some minor, some patch => some { major, minor, patch }
    | _, _, _ => none
  | _ => none

/-! ## Manifest entry & line grammar -/

/-- One artifact line of `.lung/MANIFEST.sha256`: `<sha256> <bytes> <platform> <path>`. -/
structure Entry where
  sha256 : String
  bytes : Nat
  platform : String
  path : String
  deriving DecidableEq, Repr

/-- Well-formedness predicate for a single manifest entry. -/
def Entry.wellFormed (e : Entry) : Bool :=
  isValidSha256 e.sha256 && (e.bytes > 0) && isValidPlatform e.platform && isSafePath e.path

/-- Render an entry in `.lung/MANIFEST.sha256` line format: `<sha256> <bytes> <platform> <path>`. -/
def Entry.renderLine (e : Entry) : String :=
  s!"{e.sha256} {e.bytes} {e.platform} {e.path}"

/-- Typed decode errors for manifest parsing. -/
inductive ParseError where
  | badColumnCount (lineNo : Nat) (got : Nat)
  | invalidSha256 (lineNo : Nat) (sha : String)
  | invalidBytes (lineNo : Nat) (raw : String)
  | zeroBytes (lineNo : Nat)
  | invalidPlatform (lineNo : Nat) (platform : String)
  | unsafePath (lineNo : Nat) (path : String)
  | duplicateArtifact (platform path : String)
  | emptyManifest
  deriving DecidableEq, Repr

/-- Parse one non-empty line `<sha256> <bytes> <platform> <path>` with strict validation. -/
def Entry.parseLine? (lineNo : Nat) (line : String) : Except ParseError Entry :=
  match splitChar ' ' line with
  | [sha, bytesRaw, platform, path] =>
    if !isValidSha256 sha then .error (.invalidSha256 lineNo sha)
    else
      match parseCanonicalNat? bytesRaw with
      | none => .error (.invalidBytes lineNo bytesRaw)
      | some b =>
        if b == 0 then .error (.zeroBytes lineNo)
        else if !isValidPlatform platform then .error (.invalidPlatform lineNo platform)
        else if !isSafePath path then .error (.unsafePath lineNo path)
        else .ok { sha256 := sha, bytes := b, platform := platform, path := path }
  | cols => .error (.badColumnCount lineNo cols.length)

/-! ## Manifest structure, uniqueness, and completeness -/

/-- Parsed `.lung/MANIFEST.sha256` manifest. -/
structure Manifest where
  entries : List Entry
  deriving DecidableEq, Repr

/-- Artifact key `(platform, path)` for uniqueness checking. -/
def Entry.key (e : Entry) : String × String := (e.platform, e.path)

/-- Find the first duplicate `(platform, path)` pair if any exists. -/
def findDuplicateKey? : List (String × String) → Option (String × String)
  | [] => none
  | k :: rest => if k ∈ rest then some k else findDuplicateKey? rest

/-- Check that no `(platform, path)` key appears more than once. -/
def noDuplicateKeys (entries : List Entry) : Bool :=
  (findDuplicateKey? (entries.map Entry.key)).isNone

private def parseLinesAux (lineNo : Nat) (acc : List Entry) : List String → Except ParseError (List Entry)
  | [] => .ok acc.reverse
  | l :: ls =>
    if l == "" then parseLinesAux (lineNo + 1) acc ls
    else do
      let e ← Entry.parseLine? lineNo l
      parseLinesAux (lineNo + 1) (e :: acc) ls

/-- Parse a full `.lung/MANIFEST.sha256` file, failing closed on empty manifest, malformed lines, or duplicate `(platform, path)`. -/
def Manifest.parse? (text : String) : Except ParseError Manifest := do
  let entries ← parseLinesAux 1 [] (splitChar '\n' text)
  if entries.isEmpty then .error .emptyManifest
  else
    match findDuplicateKey? (entries.map Entry.key) with
    | some (plat, path) => .error (.duplicateArtifact plat path)
    | none => .ok { entries }

/-- Render a manifest back to `.lung/MANIFEST.sha256` text. -/
def Manifest.render (m : Manifest) : String :=
  "\n".intercalate (m.entries.map Entry.renderLine)

/-- Filter manifest entries for a single target platform triple. -/
def forPlatform (platform : String) (m : Manifest) : List Entry :=
  m.entries.filter (fun e => e.platform == platform)

/-- Render `<sha256>  <path>` lines suitable for `sha256sum -c`. -/
def sha256CheckLines (platform : String) (m : Manifest) : List String :=
  (forPlatform platform m).map (fun e => s!"{e.sha256}  {e.path}")

/-- Distinct platforms listed in the manifest (in first-seen order). -/
def Manifest.platforms (m : Manifest) : List String :=
  (m.entries.map (·.platform)).eraseDups

/-- Count how many entries in `m` match `(platform, path)`. -/
def countArtifact (m : Manifest) (platform path : String) : Nat :=
  (m.entries.filter (fun e => e.platform == platform && e.path == path)).length

/-- **Completeness**: the manifest is non-empty, has no duplicate `(platform, path)`, every entry is well-formed,
    and every binary in `requiredBins` appears **exactly once** for every listed platform. -/
def complete (requiredBins : List String) (m : Manifest) : Bool :=
  !m.entries.isEmpty &&
  noDuplicateKeys m.entries &&
  m.entries.all Entry.wellFormed &&
  m.platforms.all (fun p => requiredBins.all (fun b => countArtifact m p b == 1))

/-! ## Fail-closed digest and size verification -/

/-- Typed verification failures for host roll artifact checking. -/
inductive VerifyError where
  | unsupportedPlatform (platform : String)
  | missingArtifact (platform path : String)
  | digestMismatch (platform path expected actual : String)
  | sizeMismatch (platform path : String) (expected actual : Nat)
  deriving DecidableEq, Repr

/-- Verify one manifest entry against an observed `(sha256, bytes)` lookup for its path. -/
def verifyEntry (observed : String → Option (String × Nat)) (e : Entry) : Except VerifyError Unit :=
  match observed e.path with
  | none => .error (.missingArtifact e.platform e.path)
  | some (actualSha, actualBytes) =>
    if actualSha != e.sha256 then
      .error (.digestMismatch e.platform e.path e.sha256 actualSha)
    else if actualBytes != e.bytes then
      .error (.sizeMismatch e.platform e.path e.bytes actualBytes)
    else
      .ok ()

/-- Verify all entries for `platform` against `observed`, failing closed on an unsupported platform or any mismatch. -/
def verifyPlatform (platform : String) (m : Manifest) (observed : String → Option (String × Nat)) :
    Except VerifyError Unit :=
  let ents := forPlatform platform m
  if ents.isEmpty then .error (.unsupportedPlatform platform)
  else ents.forM (verifyEntry observed)

/-! ## JSON Codecs (`LeanJson.Compat`) -/

def Entry.toJson (e : Entry) : Json :=
  Json.mkObj [
    ("sha256", .str e.sha256),
    ("bytes", .num (JsonNumber.fromInt e.bytes)),
    ("platform", .str e.platform),
    ("path", .str e.path)
  ]

def Entry.ofJson? (j : Json) : Except String Entry := do
  let sha256 ← j.getObjValAs? String "sha256"
  let bytesNat ← j.getObjValAs? Nat "bytes"
  let platform ← j.getObjValAs? String "platform"
  let path ← j.getObjValAs? String "path"
  let e : Entry := { sha256, bytes := bytesNat, platform, path }
  if e.wellFormed then pure e else throw "invalid release manifest entry"

/-! ## Theorems -/

/-- **Platform filter soundness**: every entry returned by `forPlatform p m` belongs to `m.entries` and has `platform = p`. -/
theorem mem_forPlatform (p : String) (m : Manifest) (e : Entry)
    (h : e ∈ forPlatform p m) : e ∈ m.entries ∧ e.platform = p := by
  simp only [forPlatform, List.mem_filter, beq_iff_eq] at h
  exact h

/-- **Platform filter completeness**: every entry in `m.entries` with `platform = p` is returned by `forPlatform p m`. -/
theorem forPlatform_of_mem (p : String) (m : Manifest) (e : Entry)
    (hm : e ∈ m.entries) (hp : e.platform = p) : e ∈ forPlatform p m := by
  simp only [forPlatform, List.mem_filter, beq_iff_eq]
  exact ⟨hm, hp⟩

/-- **Unsupported platform fails closed**: if `forPlatform p m = []`, `verifyPlatform` returns `.error (.unsupportedPlatform p)`. -/
theorem verifyPlatform_empty_fails (p : String) (m : Manifest) (obs : String → Option (String × Nat))
    (hempty : forPlatform p m = []) :
    verifyPlatform p m obs = .error (.unsupportedPlatform p) := by
  simp [verifyPlatform, hempty]

/-- **Single-entry verification equivalence**: `verifyEntry obs e = .ok ()` iff `obs e.path = some (e.sha256, e.bytes)`. -/
theorem verifyEntry_ok_iff (obs : String → Option (String × Nat)) (e : Entry) :
    verifyEntry obs e = .ok () ↔ obs e.path = some (e.sha256, e.bytes) := by
  unfold verifyEntry
  cases h : obs e.path with
  | none =>
    simp
  | some p =>
    rcases p with ⟨sha, bytes⟩
    simp only [bne_iff_ne, ne_eq]
    by_cases hsha : sha = e.sha256
    · by_cases hbytes : bytes = e.bytes
      · simp [hsha, hbytes]
      · simp [hsha, hbytes]
    · simp [hsha]

private theorem list_forM_ok_iff {α ε : Type} (f : α → Except ε Unit) :
    ∀ (xs : List α), xs.forM f = .ok () ↔ ∀ x ∈ xs, f x = .ok ()
  | [] => by simp [List.forM, pure, Except.pure]
  | x :: xs => by
    simp only [List.forM, List.mem_cons]
    cases hx : f x with
    | error e =>
      simp only [bind, Except.bind, reduceCtorEq, false_iff]
      intro h
      have hbad := h x (Or.inl rfl)
      simp [hx] at hbad
    | ok u =>
      simp only [bind, Except.bind]
      rw [list_forM_ok_iff f xs]
      constructor
      · intro h y hy
        rcases hy with rfl | hy
        · exact hx
        · exact h y hy
      · intro h y hy
        exact h y (Or.inr hy)

/-- **Platform verification soundness**: if `verifyPlatform p m obs = .ok ()`, then `forPlatform p m ≠ []`
    and every entry `e ∈ m.entries` with `e.platform = p` matches `obs e.path = some (e.sha256, e.bytes)`. -/
theorem verifyPlatform_ok_implies_all_match (p : String) (m : Manifest)
    (obs : String → Option (String × Nat))
    (hok : verifyPlatform p m obs = .ok ()) :
    forPlatform p m ≠ [] ∧ ∀ e ∈ m.entries, e.platform = p → obs e.path = some (e.sha256, e.bytes) := by
  dsimp only [verifyPlatform] at hok
  split at hok
  · cases hok
  · rename_i hne
    have hne' : forPlatform p m ≠ [] := by
      intro heq
      simp [heq] at hne
    rw [list_forM_ok_iff] at hok
    refine ⟨hne', fun e he hp => ?_⟩
    have hmem : e ∈ forPlatform p m := forPlatform_of_mem p m e he hp
    exact (verifyEntry_ok_iff obs e).mp (hok e hmem)

/-- **Digest mismatch fails closed**: if `e ∈ m.entries`, `e.platform = p`, and `obs e.path` has a different digest,
    then `verifyPlatform p m obs` never returns `.ok ()`. -/
theorem verifyPlatform_mismatch_fails (p : String) (m : Manifest)
    (obs : String → Option (String × Nat)) (e : Entry) (badSha : String) (actualBytes : Nat)
    (he : e ∈ m.entries) (hp : e.platform = p)
    (hobs : obs e.path = some (badSha, actualBytes)) (hneq : badSha ≠ e.sha256) :
    verifyPlatform p m obs ≠ .ok () := by
  intro hok
  have hmatch := (verifyPlatform_ok_implies_all_match p m obs hok).2 e he hp
  rw [hobs] at hmatch
  injection hmatch with hpair
  exact hneq (congrArg Prod.fst hpair)

/-- **Completeness guarantees presence**: if `complete requiredBins m = true`, `p ∈ m.platforms`, and `b ∈ requiredBins`,
    then `m.entries` contains an entry for `(p, b)`. -/
theorem complete_implies_present (requiredBins : List String) (m : Manifest) (p b : String)
    (hc : complete requiredBins m = true) (hp : p ∈ m.platforms) (hb : b ∈ requiredBins) :
    ∃ e ∈ m.entries, e.platform = p ∧ e.path = b := by
  simp only [complete, Bool.and_eq_true, List.all_eq_true, beq_iff_eq] at hc
  have hcount : countArtifact m p b = 1 := hc.2 p hp b hb
  unfold countArtifact at hcount
  cases hfilt : m.entries.filter (fun e => e.platform == p && e.path == b) with
  | nil => simp [hfilt] at hcount
  | cons e _ =>
    have hmem : e ∈ m.entries.filter (fun e => e.platform == p && e.path == b) := by
      rw [hfilt]; exact List.mem_cons_self
    simp only [List.mem_filter, Bool.and_eq_true, beq_iff_eq] at hmem
    exact ⟨e, hmem.1, hmem.2.1, hmem.2.2⟩

/-! ## Non-vacuity witnesses -/

private def sampleSha1 : String :=
  "0123456789abcdef0123456789abcdef0123456789abcdef0123456789abcdef"

private def sampleSha2 : String :=
  "fedcba9876543210fedcba9876543210fedcba9876543210fedcba9876543210"

private def sampleEntry1 : Entry :=
  { sha256 := sampleSha1, bytes := 2842552, platform := "x86_64-linux-gnu", path := "bin/lung-protected" }

private def sampleEntry2 : Entry :=
  { sha256 := sampleSha2, bytes := 82296160, platform := "x86_64-linux-gnu", path := "bin/lung-agent" }

private def sampleManifest : Manifest :=
  { entries := [sampleEntry1, sampleEntry2] }

private def sampleObs (path : String) : Option (String × Nat) :=
  if path == "bin/lung-protected" then some (sampleSha1, 2842552)
  else if path == "bin/lung-agent" then some (sampleSha2, 82296160)
  else none

/-- Witness: `SemVer.parse?` accepts `"0.1.0"` (and trailing newline `"0.1.0\n"`) and rejects malformed versions. -/
example :
    SemVer.parse? "0.1.0" = some { major := 0, minor := 1, patch := 0 } ∧
    SemVer.parse? "0.1.0\n" = some { major := 0, minor := 1, patch := 0 } ∧
    SemVer.parse? "v0.1.0" = none ∧
    SemVer.parse? "01.0.0" = none ∧
    SemVer.parse? "0.1" = none := by
  decide

/-- Witness: `SemVer.render` produces `"0.1.0"` and roundtrips through `SemVer.parse?`. -/
example :
    let v : SemVer := { major := 0, minor := 1, patch := 0 }
    SemVer.parse? v.render = some v := by
  decide

/-- Witness: `Entry.parseLine?` roundtrips `Entry.renderLine` on a valid artifact line. -/
example :
    Entry.parseLine? 1 sampleEntry1.renderLine = .ok sampleEntry1 := by
  decide

/-- Witness: `Entry.parseLine?` fails closed on invalid hex, zero bytes, and non-relative or traversal paths. -/
example :
    (Entry.parseLine? 1 "abcd 10 x86_64-linux-gnu bin/lung-agent").isOk = false ∧
    (Entry.parseLine? 1 (sampleSha1 ++ " 0 x86_64-linux-gnu bin/lung-agent")).isOk = false ∧
    (Entry.parseLine? 1 (sampleSha1 ++ " 10 x86_64-linux-gnu ../evil")).isOk = false ∧
    (Entry.parseLine? 1 (sampleSha1 ++ " 10 x86_64-linux-gnu /abs/path")).isOk = false := by
  decide

/-- Witness: `Manifest.parse?` accepts valid multi-line manifests and rejects duplicate `(platform, path)`. -/
example :
    Manifest.parse? sampleManifest.render = .ok sampleManifest := by
  decide +kernel

example :
    Manifest.parse? (sampleEntry1.renderLine ++ "\n" ++ sampleEntry1.renderLine) =
      .error (.duplicateArtifact "x86_64-linux-gnu" "bin/lung-protected") := by
  decide +kernel

/-- Witness: `complete` succeeds when every required binary appears once per platform, and fails if one is missing. -/
example :
    complete ["bin/lung-protected", "bin/lung-agent"] sampleManifest = true := by
  decide +kernel

example :
    complete ["bin/lung-protected", "bin/lung-agent", "bin/lung-serve"] sampleManifest = false := by
  decide +kernel

/-- Witness: `sha256CheckLines` formats `<sha256>  <path>` for `sha256sum -c`. -/
example :
    sha256CheckLines "x86_64-linux-gnu" sampleManifest =
      [sampleSha1 ++ "  bin/lung-protected", sampleSha2 ++ "  bin/lung-agent"] := by
  decide

/-- Witness: `verifyPlatform` succeeds when all artifacts match, and fails closed on mismatch or missing platform. -/
example :
    verifyPlatform "x86_64-linux-gnu" sampleManifest sampleObs = .ok () ∧
    verifyPlatform "aarch64-linux-gnu" sampleManifest sampleObs = .error (.unsupportedPlatform "aarch64-linux-gnu") ∧
    verifyPlatform "x86_64-linux-gnu" sampleManifest (fun _ => none) =
      .error (.missingArtifact "x86_64-linux-gnu" "bin/lung-protected") ∧
    verifyPlatform "x86_64-linux-gnu" sampleManifest
      (fun p => if p == "bin/lung-protected" then some (sampleSha2, 2842552) else sampleObs p) =
      .error (.digestMismatch "x86_64-linux-gnu" "bin/lung-protected" sampleSha1 sampleSha2) ∧
    verifyPlatform "x86_64-linux-gnu" sampleManifest
      (fun p => if p == "bin/lung-protected" then some (sampleSha1, 999) else sampleObs p) =
      .error (.sizeMismatch "x86_64-linux-gnu" "bin/lung-protected" 2842552 999) := by
  decide

end LungSpec.ReleaseManifest
