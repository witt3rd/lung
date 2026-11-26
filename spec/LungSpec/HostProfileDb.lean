import Lean.Data.Json
import LungSpec.HostCredentials
import LungSpec.JsonRead
import LungSpec.RepoUrl
/-! # LungSpec.HostProfileDb: typed `lung.host_profiles` row and canonical JSON codec (decision 0080, **unwired**)

Slice 1 of 2 for zero-config host bootstrap: a worker host boots with only a database pointer
and credential from the secret manager; all host configuration lives in `lung.host_profiles`.
Unwired spec module: imported by nothing in `impl/`.

1. **`HostProfileRow`**: typed representation of `lung.host_profiles`:
   - `hostId`: non-empty host identifier (`isSafeWord`)
   - `labels`: host capability/routing labels (`List String`, each non-empty)
   - `repos`: served project names (`List String`, each `RepoUrl.validName`)
   - `repoUrls`: explicit per-project clone URLs (`List (String × String)`, each key `RepoUrl.validName` and value non-empty)
   - `repoUrlTemplate`: optional clone URL template (`{name}` placeholder, checked via `RepoUrl.cnt`)
   - `credentials`: credential bindings referencing secret-manager scopes, OAuth login stores, or brokers
     (reusing `HostCredentials.CredentialBinding` — never raw secret values)
   - `limits`: machine/money protection limits (`HostLimits`: `callsPerHour`, `httpMs`, `pyMs`, `fusePico`, `claimReserveGb`)
   - `telemetrySink`: optional telemetry sink (`TelemetrySinkConfig`: `url`, `table`, `batchSize`)
   - `judge`: optional judge configuration (`JudgeConfig`: `model`, `url`, `timeoutMs` — never raw API keys)
   - `updatedAt`: ISO-8601 / RFC-3339 timestamp string (non-empty)

2. **Canonical JSON encode/decode (`HostProfileRow.toJson` / `HostProfileRow.ofJson`)**:
   - Fail-closed on missing required fields (`host_id`, `updated_at`), wrong types, empty/non-safe identifiers,
     invalid repo names, invalid credential bindings (unknown project or non-safe launcher words),
     non-positive limits, invalid template, or raw secret keys (`secret`, `api_key`, `password`, `token`, `private_key`).
   - Soundness theorem `ofJson_wellFormed`: every row accepted by `ofJson` satisfies `HostProfileRow.wellFormed`.
   - Refusal theorems: `ofJson_missing_hostId`, `ofJson_rawSecret_refused`.

Generic: no machine, network address, project, forge, or person is named. -/

namespace LungSpec.HostProfileDb

open Lean
open LungSpec.HostCredentials (isSafeWord launcherSafe BindingKind CredentialBinding)
open LungSpec.Records (mkObj_get)

/-- Typed refusal reasons for `HostProfileRow.ofJson`, naming the offending field. -/
inductive Refusal where
  | missing (key : String)
  | wrongType (key : String)
  | empty (key : String)
  | unsafeWord (key : String)
  | invalidRepoName (key : String) (name : String)
  | foreignCredentialProject (ref : String) (project : String)
  | rawSecretForbidden (key : String)
  | nonPositiveLimit (key : String)
  | invalidTemplate (key : String)
  deriving DecidableEq, Repr

instance {ε α : Type} [DecidableEq ε] [DecidableEq α] : DecidableEq (Except ε α) := fun a b =>
  match a, b with
  | .error x, .error y => if h : x = y then isTrue (by rw [h]) else isFalse (by intro e; cases e; exact h rfl)
  | .ok x, .ok y => if h : x = y then isTrue (by rw [h]) else isFalse (by intro e; cases e; exact h rfl)
  | .error _, .ok _ => isFalse (by intro e; cases e)
  | .ok _, .error _ => isFalse (by intro e; cases e)

/-- Machine- and money-protecting limits stored on a host profile (never model-window caps). -/
structure HostLimits where
  callsPerHour   : Nat := 300
  httpMs         : Nat := 90000
  pyMs           : Nat := 600000
  fusePico       : Option Nat := none
  claimReserveGb : Nat := 0
  deriving DecidableEq, Repr

/-- Telemetry sink destination stored on a host profile (never raw credentials). -/
structure TelemetrySinkConfig where
  url       : String
  table     : String
  batchSize : Nat := 64
  deriving DecidableEq, Repr

/-- Judge routing configuration (model, endpoint, silence bound — never an API key). -/
structure JudgeConfig where
  model     : String
  url       : String
  timeoutMs : Nat := 100000
  deriving DecidableEq, Repr

/-- Typed row of `lung.host_profiles`. -/
structure HostProfileRow where
  hostId          : String
  labels          : List String := []
  repos           : List String := []
  repoUrls        : List (String × String) := []
  repoUrlTemplate : Option String := none
  credentials     : List CredentialBinding := []
  limits          : HostLimits := {}
  telemetrySink   : Option TelemetrySinkConfig := none
  judge           : Option JudgeConfig := none
  updatedAt       : String
  deriving DecidableEq, Repr

/-- Well-formedness of `HostLimits`: `callsPerHour`, `httpMs`, `pyMs`, and any `fusePico` are strictly positive. -/
def HostLimits.wellFormed (l : HostLimits) : Bool :=
  0 < l.callsPerHour && 0 < l.httpMs && 0 < l.pyMs &&
  match l.fusePico with | none => true | some f => 0 < f

/-- Well-formedness of `JudgeConfig`: `model` and `url` are non-empty and `timeoutMs > 0`. -/
def JudgeConfig.wellFormed (j : JudgeConfig) : Bool :=
  !j.model.isEmpty && !j.url.isEmpty && 0 < j.timeoutMs

/-- Well-formedness of `TelemetrySinkConfig`: `url` and `table` are non-empty and `batchSize > 0`. -/
def TelemetrySinkConfig.wellFormed (s : TelemetrySinkConfig) : Bool :=
  !s.url.isEmpty && !s.table.isEmpty && 0 < s.batchSize

/-- Well-formedness of a `HostProfileRow` (all identifiers, repo names, credential bindings, limits, sink, judge). -/
def HostProfileRow.wellFormed (r : HostProfileRow) : Bool :=
  isSafeWord r.hostId &&
  !r.updatedAt.isEmpty &&
  r.labels.all (fun s => !s.isEmpty) &&
  r.repos.all RepoUrl.validName &&
  r.repoUrls.all (fun kv => RepoUrl.validName kv.1 && !kv.2.isEmpty) &&
  (match r.repoUrlTemplate with | none => true | some t => RepoUrl.cnt t.toList != 0) &&
  r.credentials.all (CredentialBinding.wellFormed r.repos) &&
  r.limits.wellFormed &&
  (match r.telemetrySink with | none => true | some s => s.wellFormed) &&
  (match r.judge with | none => true | some j => j.wellFormed)

/-! ## Canonical JSON Encoding -/

private def bindingKindFields : BindingKind → List (String × Json)
  | .scope launcher names =>
    [("scope", Json.mkObj [("launcher", Json.arr (launcher.map Json.str).toArray),
                           ("names", Json.arr (names.map Json.str).toArray)])]
  | .login store =>
    [("login", Json.mkObj [("store", Json.str store)])]
  | .broker endpoint identity =>
    [("broker", Json.mkObj [("endpoint", Json.str endpoint), ("identity", Json.str identity)])]

private def bindingToJson (b : CredentialBinding) : Json :=
  Json.mkObj ([("project", Json.str b.project)] ++ bindingKindFields b.kind)

private def limitsToJson (l : HostLimits) : Json :=
  Json.mkObj [
    ("calls_per_hour", (l.callsPerHour : Json)),
    ("http_ms", (l.httpMs : Json)),
    ("py_ms", (l.pyMs : Json)),
    ("fuse_pico", match l.fusePico with | none => Json.null | some n => (n : Json)),
    ("claim_reserve_gb", (l.claimReserveGb : Json))
  ]

private def sinkToJson (s : TelemetrySinkConfig) : Json :=
  Json.mkObj [
    ("url", Json.str s.url),
    ("table", Json.str s.table),
    ("batch_size", (s.batchSize : Json))
  ]

private def judgeToJson (j : JudgeConfig) : Json :=
  Json.mkObj [
    ("model", Json.str j.model),
    ("url", Json.str j.url),
    ("timeout_ms", (j.timeoutMs : Json))
  ]

/-- Canonical field list of `HostProfileRow` (distinct keys in fixed order). -/
def HostProfileRow.fields (r : HostProfileRow) : List (String × Json) :=
  [ ("host_id", Json.str r.hostId),
    ("labels", Json.arr (r.labels.map Json.str).toArray),
    ("repos", Json.arr (r.repos.map Json.str).toArray),
    ("repo_urls", Json.mkObj (r.repoUrls.map fun kv => (kv.1, Json.str kv.2))),
    ("repo_url_template", match r.repoUrlTemplate with | none => Json.null | some t => Json.str t),
    ("credentials", Json.mkObj (r.credentials.map fun b => (b.ref, bindingToJson b))),
    ("limits", limitsToJson r.limits),
    ("telemetry_sink", match r.telemetrySink with | none => Json.null | some s => sinkToJson s),
    ("judge", match r.judge with | none => Json.null | some j => judgeToJson j),
    ("updated_at", Json.str r.updatedAt) ]

/-- Canonical key order of `HostProfileRow.fields`. -/
def HostProfileRow.keys : List String :=
  ["host_id", "labels", "repos", "repo_urls", "repo_url_template", "credentials", "limits", "telemetry_sink", "judge", "updated_at"]

/-- Canonical JSON encoding of `HostProfileRow`. -/
def HostProfileRow.toJson (r : HostProfileRow) : Json :=
  Json.mkObj r.fields

/-! ## Fail-Closed JSON Decoding -/

private def fieldOf (j : Json) (k : String) : Option Json :=
  match j.getObjVal? k with | .ok .null => none | .ok v => some v | .error _ => none

private def reqStr (j : Json) (k : String) : Except Refusal String :=
  match fieldOf j k with
  | none => .error (.missing k)
  | some (.str s) => if s.isEmpty then .error (.empty k) else .ok s
  | some _ => .error (.wrongType k)

private def optStr (j : Json) (k : String) : Except Refusal (Option String) :=
  match fieldOf j k with
  | none => .ok none
  | some (.str s) => if s.isEmpty then .error (.empty k) else .ok (some s)
  | some _ => .error (.wrongType k)

private def reqPosNat (j : Json) (k : String) : Except Refusal Nat :=
  match fieldOf j k with
  | none => .error (.missing k)
  | some v =>
    match v.getNat? with
    | .ok n => if 0 < n then .ok n else .error (.nonPositiveLimit k)
    | .error _ => .error (.wrongType k)

private def optPosNat (j : Json) (k : String) : Except Refusal (Option Nat) :=
  match fieldOf j k with
  | none => .ok none
  | some v =>
    match v.getNat? with
    | .ok n => if 0 < n then .ok (some n) else .error (.nonPositiveLimit k)
    | .error _ => .error (.wrongType k)

private def optNat0 (j : Json) (k : String) : Except Refusal Nat :=
  match fieldOf j k with
  | none => .ok 0
  | some v =>
    match v.getNat? with
    | .ok n => .ok n
    | .error _ => .error (.wrongType k)

private def mapStrs (key : String) (xs : List Json) : Except Refusal (List String) :=
  xs.mapM fun
    | .str s => if s.isEmpty then .error (.empty key) else .ok s
    | _ => .error (.wrongType key)

private def mapSafeWords (key : String) (xs : List Json) : Except Refusal (List String) :=
  xs.mapM fun
    | .str s => if isSafeWord s then .ok s else .error (.unsafeWord key)
    | _ => .error (.wrongType key)

private def mapRepoNames (key : String) (xs : List Json) : Except Refusal (List String) :=
  xs.mapM fun
    | .str s => if RepoUrl.validName s then .ok s else .error (.invalidRepoName key s)
    | _ => .error (.wrongType key)

private def rawSecretKeys : List String :=
  ["secret", "api_key", "password", "token", "private_key"]

private def checkNoRawSecret (ref : String) (bj : Json) : Except Refusal Unit :=
  match rawSecretKeys.find? (fun k => (fieldOf bj k).isSome) with
  | some k => .error (.rawSecretForbidden s!"credentials.{ref}.{k}")
  | none => .ok ()

private def decodeScope (ref : String) (sj : Json) : Except Refusal BindingKind := do
  let l ← match fieldOf sj "launcher" with
    | some (.arr xs) => mapSafeWords s!"credentials.{ref}.scope.launcher" xs.toList
    | none => .error (.missing s!"credentials.{ref}.scope.launcher")
    | some _ => .error (.wrongType s!"credentials.{ref}.scope.launcher")
  let n ← match fieldOf sj "names" with
    | some (.arr xs) => mapSafeWords s!"credentials.{ref}.scope.names" xs.toList
    | none => .error (.missing s!"credentials.{ref}.scope.names")
    | some _ => .error (.wrongType s!"credentials.{ref}.scope.names")
  if l.isEmpty || n.isEmpty then .error (.empty s!"credentials.{ref}.scope")
  else .ok (.scope l n)

private def decodeBindingKind (ref : String) (bj : Json) : Except Refusal BindingKind :=
  match fieldOf bj "scope", fieldOf bj "login", fieldOf bj "broker" with
  | some (.obj sj), none, none => decodeScope ref (.obj sj)
  | none, some (.obj lj), none => do
    let store ← reqStr (.obj lj) "store"
    .ok (.login store)
  | none, none, some (.obj bj') => do
    let ep ← reqStr (.obj bj') "endpoint"
    let id ← reqStr (.obj bj') "identity"
    if isSafeWord id then .ok (.broker ep id)
    else .error (.unsafeWord s!"credentials.{ref}.broker.identity")
  | _, _, _ => .error (.wrongType s!"credentials.{ref}")

private def decodeBinding (repos : List String) (ref : String) (bj : Json) :
    Except Refusal CredentialBinding := do
  if !isSafeWord ref then .error (.unsafeWord s!"credentials.{ref}")
  checkNoRawSecret ref bj
  let proj ← reqStr bj "project"
  if !(proj ∈ repos) then .error (.foreignCredentialProject ref proj)
  let bk ← decodeBindingKind ref bj
  .ok ⟨ref, proj, bk⟩

private def decodeLabels (j : Json) : Except Refusal (List String) :=
  match fieldOf j "labels" with
  | none => .ok []
  | some (.arr xs) => mapStrs "labels" xs.toList
  | some _ => .error (.wrongType "labels")

private def decodeRepos (j : Json) : Except Refusal (List String) :=
  match fieldOf j "repos" with
  | none => .ok []
  | some (.arr xs) => mapRepoNames "repos" xs.toList
  | some _ => .error (.wrongType "repos")

private def decodeRepoUrlEntry (kv : String × Json) : Except Refusal (String × String) :=
  if !RepoUrl.validName kv.1 then .error (.invalidRepoName "repo_urls" kv.1)
  else match kv.2 with
    | .str u => if u.isEmpty then .error (.empty s!"repo_urls.{kv.1}") else .ok (kv.1, u)
    | _ => .error (.wrongType s!"repo_urls.{kv.1}")

private def decodeRepoUrls (j : Json) : Except Refusal (List (String × String)) :=
  match fieldOf j "repo_urls" with
  | none => .ok []
  | some (.obj o) => o.toList.mapM decodeRepoUrlEntry
  | some _ => .error (.wrongType "repo_urls")

private def decodeRepoUrlTemplate (j : Json) : Except Refusal (Option String) := do
  let tmpl ← optStr j "repo_url_template"
  match tmpl with
  | none => .ok none
  | some t =>
    if RepoUrl.cnt t.toList = 0 then .error (.invalidTemplate "repo_url_template")
    else .ok (some t)

private def decodeCredentials (repos : List String) (j : Json) : Except Refusal (List CredentialBinding) :=
  match fieldOf j "credentials" with
  | none => .ok []
  | some (.obj o) => o.toList.mapM (fun kv => decodeBinding repos kv.1 kv.2)
  | some _ => .error (.wrongType "credentials")

private def decodeLimits (j : Json) : Except Refusal HostLimits :=
  match fieldOf j "limits" with
  | none => .ok {}
  | some (.obj o) => do
    let lj := Json.obj o
    let cph ← reqPosNat lj "calls_per_hour"
    let hms ← reqPosNat lj "http_ms"
    let pms ← reqPosNat lj "py_ms"
    let fp ← optPosNat lj "fuse_pico"
    let cr ← optNat0 lj "claim_reserve_gb"
    .ok ⟨cph, hms, pms, fp, cr⟩
  | some _ => .error (.wrongType "limits")

private def decodeSink (j : Json) : Except Refusal (Option TelemetrySinkConfig) :=
  match fieldOf j "telemetry_sink" with
  | none => .ok none
  | some (.obj o) => do
    let sj := Json.obj o
    let url ← reqStr sj "url"
    let table ← reqStr sj "table"
    let bs ← reqPosNat sj "batch_size"
    .ok (some ⟨url, table, bs⟩)
  | some _ => .error (.wrongType "telemetry_sink")

private def decodeJudge (j : Json) : Except Refusal (Option JudgeConfig) :=
  match fieldOf j "judge" with
  | none => .ok none
  | some (.obj o) => do
    let jj := Json.obj o
    checkNoRawSecret "judge" jj
    let model ← reqStr jj "model"
    let url ← reqStr jj "url"
    let tms ← reqPosNat jj "timeout_ms"
    .ok (some ⟨model, url, tms⟩)
  | some _ => .error (.wrongType "judge")

/-- Decode a `HostProfileRow` from JSON, failing closed on missing required fields,
invalid references, raw secrets, or non-positive limits. -/
def HostProfileRow.ofJson (j : Json) : Except Refusal HostProfileRow := do
  let hostId ← reqStr j "host_id"
  if !isSafeWord hostId then .error (.unsafeWord "host_id")
  let labels ← decodeLabels j
  let repos ← decodeRepos j
  let repoUrls ← decodeRepoUrls j
  let tmpl ← decodeRepoUrlTemplate j
  let creds ← decodeCredentials repos j
  let limits ← decodeLimits j
  let sink ← decodeSink j
  let judge ← decodeJudge j
  let updatedAt ← reqStr j "updated_at"
  .ok ⟨hostId, labels, repos, repoUrls, tmpl, creds, limits, sink, judge, updatedAt⟩

/-! ## Theorems -/

/-- Canonical `HostProfileRow.toJson` exposes each field under its exact key. -/
theorem HostProfileRow.get {r : HostProfileRow} {k : String} {v : Json}
    (hm : (k, v) ∈ r.fields) : r.toJson.getObjVal? k = .ok v :=
  mkObj_get r.fields HostProfileRow.keys (by simp [HostProfileRow.fields, HostProfileRow.keys]) (by decide) hm

/-- Missing `host_id` always fails closed. -/
theorem ofJson_missing_hostId (j : Json) (h : fieldOf j "host_id" = none) :
    HostProfileRow.ofJson j = .error (.missing "host_id") := by
  unfold HostProfileRow.ofJson
  simp [reqStr, h, bind, Except.bind]

/-- Any credential binding containing a raw secret key fails closed before project/kind checks. -/
theorem decodeBinding_rawSecret_refused (repos : List String) (ref k : String) (bj : Json)
    (hs : isSafeWord ref = true)
    (hsec : checkNoRawSecret ref bj = .error (.rawSecretForbidden k)) :
    decodeBinding repos ref bj = .error (.rawSecretForbidden k) := by
  unfold decodeBinding
  simp [hs, hsec, bind, Except.bind]

private theorem mapStrs_ok (key : String) (xs : List Json) (ss : List String)
    (h : mapStrs key xs = .ok ss) : ∀ s ∈ ss, !s.isEmpty = true := by
  induction xs generalizing ss with
  | nil =>
    simp only [mapStrs, List.mapM_nil, Pure.pure, Except.pure, Except.ok.injEq] at h
    subst h; simp
  | cons hd tl ih =>
    simp only [mapStrs, List.mapM_cons, Bind.bind, Except.bind] at h
    cases hd with
    | str s =>
      dsimp only at h
      by_cases he : s.isEmpty = true
      · simp [he] at h
      · simp only [he, Bool.false_eq_true, ↓reduceIte] at h
        cases hm : mapStrs key tl with
        | error e => simp only [mapStrs] at hm; rw [hm] at h; cases h
        | ok rest =>
          simp only [mapStrs] at hm; rw [hm] at h
          simp only [Pure.pure, Except.pure, Except.ok.injEq] at h; subst h
          intro x hx
          rcases List.mem_cons.mp hx with rfl | htl
          · simp [he]
          · exact ih rest hm x htl
    | _ => simp at h

private theorem mapSafeWords_ok (key : String) (xs : List Json) (ws : List String)
    (h : mapSafeWords key xs = .ok ws) : ∀ w ∈ ws, isSafeWord w = true := by
  induction xs generalizing ws with
  | nil =>
    simp only [mapSafeWords, List.mapM_nil, Pure.pure, Except.pure, Except.ok.injEq] at h
    subst h; simp
  | cons hd tl ih =>
    simp only [mapSafeWords, List.mapM_cons, Bind.bind, Except.bind] at h
    cases hd with
    | str s =>
      dsimp only at h
      by_cases hs : isSafeWord s = true
      · simp only [hs, ↓reduceIte] at h
        cases hm : mapSafeWords key tl with
        | error e => simp only [mapSafeWords] at hm; rw [hm] at h; cases h
        | ok rest =>
          simp only [mapSafeWords] at hm; rw [hm] at h
          simp only [Pure.pure, Except.pure, Except.ok.injEq] at h; subst h
          intro w hw
          rcases List.mem_cons.mp hw with rfl | htl
          · exact hs
          · exact ih rest hm w htl
      · simp [hs] at h
    | _ => simp at h

private theorem mapRepoNames_ok (key : String) (xs : List Json) (rs : List String)
    (h : mapRepoNames key xs = .ok rs) : ∀ r ∈ rs, RepoUrl.validName r = true := by
  induction xs generalizing rs with
  | nil =>
    simp only [mapRepoNames, List.mapM_nil, Pure.pure, Except.pure, Except.ok.injEq] at h
    subst h; simp
  | cons hd tl ih =>
    simp only [mapRepoNames, List.mapM_cons, Bind.bind, Except.bind] at h
    cases hd with
    | str s =>
      dsimp only at h
      by_cases hv : RepoUrl.validName s = true
      · simp only [hv, ↓reduceIte] at h
        cases hm : mapRepoNames key tl with
        | error e => simp only [mapRepoNames] at hm; rw [hm] at h; cases h
        | ok rest =>
          simp only [mapRepoNames] at hm; rw [hm] at h
          simp only [Pure.pure, Except.pure, Except.ok.injEq] at h; subst h
          intro r hr
          rcases List.mem_cons.mp hr with rfl | htl
          · exact hv
          · exact ih rest hm r htl
      · simp [hv] at h
    | _ => simp at h

private theorem reqStr_ne_empty {j : Json} {k s : String} (h : reqStr j k = .ok s) :
    s.isEmpty = false := by
  unfold reqStr at h
  cases hf : fieldOf j k with
  | none => simp [hf] at h
  | some v =>
    rw [hf] at h
    cases v with
    | str x =>
      by_cases he : x.isEmpty = true
      · simp [he] at h
      · simp only [he, Bool.false_eq_true, ↓reduceIte, Except.ok.injEq] at h
        subst h; cases hx : x.isEmpty <;> simp_all
    | _ => simp at h

private theorem reqPosNat_pos {j : Json} {k : String} {n : Nat} (h : reqPosNat j k = .ok n) :
    0 < n := by
  unfold reqPosNat at h
  cases hf : fieldOf j k with
  | none => simp [hf] at h
  | some v =>
    rw [hf] at h
    cases hn : v.getNat? with
    | error e => simp [hn] at h
    | ok m =>
      simp only [hn] at h
      split at h
      · cases h; assumption
      · cases h

private theorem optPosNat_pos {j : Json} {k : String} {on : Option Nat} (h : optPosNat j k = .ok on) :
    match on with | none => True | some n => 0 < n := by
  unfold optPosNat at h
  cases hf : fieldOf j k with
  | none => simp [hf] at h; subst h; trivial
  | some v =>
    rw [hf] at h
    cases hn : v.getNat? with
    | error e => simp [hn] at h
    | ok m =>
      simp only [hn] at h
      split at h
      · cases h; assumption
      · cases h

private def bkWellFormed : BindingKind → Bool
  | .scope launcher names => launcherSafe launcher && launcherSafe names
  | .login store => !store.isEmpty
  | .broker endpoint identity => !endpoint.isEmpty && isSafeWord identity

private theorem decodeScope_wellFormed (ref : String) (sj : Json) (bk : BindingKind)
    (hbk : decodeScope ref sj = .ok bk) : bkWellFormed bk = true := by
  unfold decodeScope at hbk
  simp only [Bind.bind, Except.bind] at hbk
  split at hbk
  · rename_i xs _
    cases hl : mapSafeWords s!"credentials.{ref}.scope.launcher" xs.toList with
    | error e => rw [hl] at hbk; cases hbk
    | ok l =>
      rw [hl] at hbk; dsimp only at hbk
      split at hbk
      · rename_i nxs _
        cases hn : mapSafeWords s!"credentials.{ref}.scope.names" nxs.toList with
        | error e => rw [hn] at hbk; cases hbk
        | ok n =>
          rw [hn] at hbk; dsimp only at hbk
          by_cases hne : (l.isEmpty || n.isEmpty) = true
          · simp [hne] at hbk
          · simp only [hne, Bool.false_eq_true, ↓reduceIte, Except.ok.injEq] at hbk
            subst hbk
            have hlne : l.isEmpty = false := by cases hl' : l.isEmpty <;> simp_all
            have hnne : n.isEmpty = false := by cases hn' : n.isEmpty <;> simp_all
            simp only [bkWellFormed, launcherSafe, Bool.and_eq_true, List.all_eq_true, hlne, hnne, Bool.not_false, true_and]
            exact ⟨mapSafeWords_ok _ _ l hl, mapSafeWords_ok _ _ n hn⟩
      · cases hbk
      · cases hbk
  · cases hbk
  · cases hbk

private theorem decodeBinding_wellFormed (repos : List String) (ref : String) (bj : Json)
    (b : CredentialBinding) (h : decodeBinding repos ref bj = .ok b) :
    b.wellFormed repos = true := by
  unfold decodeBinding at h
  simp only [Bind.bind, Except.bind] at h
  split at h; · cases h
  rename_i hsafe
  cases hsec : checkNoRawSecret ref bj with
  | error e => rw [hsec] at h; cases h
  | ok _ =>
    rw [hsec] at h; dsimp only at h
    cases hp : reqStr bj "project" with
    | error e => rw [hp] at h; cases h
    | ok proj =>
      rw [hp] at h; dsimp only at h
      split at h; · cases h
      rename_i hmem
      cases hbk : decodeBindingKind ref bj with
      | error e => rw [hbk] at h; cases h
      | ok bk =>
        rw [hbk] at h
        simp only [Except.ok.injEq] at h
        subst h
        simp only [CredentialBinding.wellFormed, Bool.and_eq_true, decide_eq_true_eq]
        have hsafe' : isSafeWord ref = true := by cases hs : isSafeWord ref <;> simp_all
        have hmem' : proj ∈ repos := by cases hm : decide (proj ∈ repos) <;> simp_all
        refine ⟨⟨hsafe', hmem'⟩, ?_⟩
        change bkWellFormed bk = true
        unfold decodeBindingKind at hbk
        split at hbk
        · exact decodeScope_wellFormed ref _ bk hbk
        · simp only [Bind.bind, Except.bind] at hbk
          cases hs : reqStr (Json.obj _) "store" with
          | error e => rw [hs] at hbk; cases hbk
          | ok s =>
            rw [hs] at hbk; cases hbk
            simp [bkWellFormed, reqStr_ne_empty hs]
        · simp only [Bind.bind, Except.bind] at hbk
          cases hep : reqStr (Json.obj _) "endpoint" with
          | error e => rw [hep] at hbk; cases hbk
          | ok ep =>
            rw [hep] at hbk; dsimp only at hbk
            cases hid : reqStr (Json.obj _) "identity" with
            | error e => rw [hid] at hbk; cases hbk
            | ok id =>
              rw [hid] at hbk
              by_cases hisw : isSafeWord id = true
              · simp only [hisw, ↓reduceIte, Except.ok.injEq] at hbk
                subst hbk
                simp [bkWellFormed, reqStr_ne_empty hep, hisw]
              · simp [hisw] at hbk
        · cases hbk

private theorem mapDecodeBinding_wellFormed (repos : List String) :
    ∀ (kvs : List (String × Json)) (acc : List CredentialBinding),
      kvs.mapM (fun kv => decodeBinding repos kv.1 kv.2) = .ok acc →
      ∀ b ∈ acc, b.wellFormed repos = true
  | [], acc, hm, b, hb => by
    simp only [List.mapM_nil, Pure.pure, Except.pure, Except.ok.injEq] at hm
    subst hm; simp at hb
  | kv :: rest, acc, hm, b, hb => by
    simp only [List.mapM_cons, Bind.bind, Except.bind] at hm
    cases h1 : decodeBinding repos kv.1 kv.2 with
    | error e => rw [h1] at hm; cases hm
    | ok b0 =>
      rw [h1] at hm; dsimp only at hm
      cases h2 : rest.mapM (fun kv => decodeBinding repos kv.1 kv.2) with
      | error e => rw [h2] at hm; cases hm
      | ok bs =>
        rw [h2] at hm
        simp only [Pure.pure, Except.pure, Except.ok.injEq] at hm
        subst hm
        rcases List.mem_cons.mp hb with rfl | htl
        · exact decodeBinding_wellFormed repos kv.1 kv.2 _ h1
        · exact mapDecodeBinding_wellFormed repos rest bs h2 b htl

private theorem decodeRepoUrls_ok (j : Json) (urls : List (String × String))
    (h : decodeRepoUrls j = .ok urls) :
    ∀ kv ∈ urls, RepoUrl.validName kv.1 = true ∧ kv.2.isEmpty = false := by
  unfold decodeRepoUrls at h
  split at h
  · cases h; simp
  · rename_i o _
    have key : ∀ (xs : List (String × Json)) (acc : List (String × String)),
        xs.mapM decodeRepoUrlEntry = .ok acc →
        ∀ kv ∈ acc, RepoUrl.validName kv.1 = true ∧ kv.2.isEmpty = false := by
      intro xs
      induction xs with
      | nil => intro acc hm kv hkv; simp only [List.mapM_nil, Pure.pure, Except.pure, Except.ok.injEq] at hm; subst hm; simp at hkv
      | cons hd tl ih =>
        intro acc hm kv hkv
        simp only [List.mapM_cons, Bind.bind, Except.bind] at hm
        cases h1 : decodeRepoUrlEntry hd with
        | error e => rw [h1] at hm; cases hm
        | ok p0 =>
          rw [h1] at hm; dsimp only at hm
          cases h2 : tl.mapM decodeRepoUrlEntry with
          | error e => rw [h2] at hm; cases hm
          | ok ps =>
            rw [h2] at hm
            simp only [Pure.pure, Except.pure, Except.ok.injEq] at hm
            subst hm
            rcases List.mem_cons.mp hkv with rfl | htl
            · unfold decodeRepoUrlEntry at h1
              split at h1
              · cases h1
              · rename_i hnv
                have hvn : RepoUrl.validName hd.1 = true := by cases hv : RepoUrl.validName hd.1 <;> simp_all
                cases h3 : hd.2 with
                | str u =>
                  rw [h3] at h1
                  by_cases hue : u.isEmpty = true
                  · simp [hue] at h1
                  · simp only [hue, Bool.false_eq_true, ↓reduceIte, Except.ok.injEq] at h1
                    subst h1
                    exact ⟨hvn, by cases hu' : u.isEmpty <;> simp_all⟩
                | _ => rw [h3] at h1; cases h1
            · exact ih ps h2 kv htl
    exact key o.toList urls h
  · cases h

private theorem decodeLimits_wellFormed (j : Json) (limits : HostLimits)
    (hlim : decodeLimits j = .ok limits) : limits.wellFormed = true := by
  unfold decodeLimits at hlim
  split at hlim
  · cases hlim; decide
  · simp only [Bind.bind, Except.bind] at hlim
    cases hcph : reqPosNat (Json.obj _) "calls_per_hour" with
    | error e => rw [hcph] at hlim; cases hlim
    | ok cph =>
      rw [hcph] at hlim; dsimp only at hlim
      cases hhms : reqPosNat (Json.obj _) "http_ms" with
      | error e => rw [hhms] at hlim; cases hlim
      | ok hms =>
        rw [hhms] at hlim; dsimp only at hlim
        cases hpms : reqPosNat (Json.obj _) "py_ms" with
        | error e => rw [hpms] at hlim; cases hlim
        | ok pms =>
          rw [hpms] at hlim; dsimp only at hlim
          cases hfp : optPosNat (Json.obj _) "fuse_pico" with
          | error e => rw [hfp] at hlim; cases hlim
          | ok fp =>
            rw [hfp] at hlim; dsimp only at hlim
            cases hcr : optNat0 (Json.obj _) "claim_reserve_gb" with
            | error e => rw [hcr] at hlim; cases hlim
            | ok cr =>
              rw [hcr] at hlim
              simp only [Except.ok.injEq] at hlim
              subst hlim
              have hp := optPosNat_pos hfp
              cases fp with
              | none => simp [HostLimits.wellFormed, reqPosNat_pos hcph, reqPosNat_pos hhms, reqPosNat_pos hpms]
              | some f => simp [HostLimits.wellFormed, reqPosNat_pos hcph, reqPosNat_pos hhms, reqPosNat_pos hpms, hp]
  · cases hlim

private theorem decodeSink_wellFormed (j : Json) (sink : Option TelemetrySinkConfig)
    (hsnk : decodeSink j = .ok sink) :
    (match sink with | none => true | some s => s.wellFormed) = true := by
  unfold decodeSink at hsnk
  split at hsnk
  · cases hsnk; rfl
  · simp only [Bind.bind, Except.bind] at hsnk
    cases hu : reqStr (Json.obj _) "url" with
    | error e => rw [hu] at hsnk; cases hsnk
    | ok u =>
      rw [hu] at hsnk; dsimp only at hsnk
      cases ht : reqStr (Json.obj _) "table" with
      | error e => rw [ht] at hsnk; cases hsnk
      | ok t =>
        rw [ht] at hsnk; dsimp only at hsnk
        cases hbs : reqPosNat (Json.obj _) "batch_size" with
        | error e => rw [hbs] at hsnk; cases hsnk
        | ok bs =>
          rw [hbs] at hsnk
          simp only [Except.ok.injEq] at hsnk
          subst hsnk
          simp [TelemetrySinkConfig.wellFormed, reqStr_ne_empty hu, reqStr_ne_empty ht, reqPosNat_pos hbs]
  · cases hsnk

private theorem decodeJudge_wellFormed (j : Json) (judge : Option JudgeConfig)
    (hjdg : decodeJudge j = .ok judge) :
    (match judge with | none => true | some jg => jg.wellFormed) = true := by
  unfold decodeJudge at hjdg
  split at hjdg
  · cases hjdg; rfl
  · simp only [Bind.bind, Except.bind] at hjdg
    cases hsec : checkNoRawSecret "judge" (Json.obj _) with
    | error e => rw [hsec] at hjdg; cases hjdg
    | ok _ =>
      rw [hsec] at hjdg; dsimp only at hjdg
      cases hm : reqStr (Json.obj _) "model" with
      | error e => rw [hm] at hjdg; cases hjdg
      | ok m =>
        rw [hm] at hjdg; dsimp only at hjdg
        cases hu : reqStr (Json.obj _) "url" with
        | error e => rw [hu] at hjdg; cases hjdg
        | ok u =>
          rw [hu] at hjdg; dsimp only at hjdg
          cases htms : reqPosNat (Json.obj _) "timeout_ms" with
          | error e => rw [htms] at hjdg; cases hjdg
          | ok tms =>
            rw [htms] at hjdg
            simp only [Except.ok.injEq] at hjdg
            subst hjdg
            simp [JudgeConfig.wellFormed, reqStr_ne_empty hm, reqStr_ne_empty hu, reqPosNat_pos htms]
  · cases hjdg

/-- **Soundness**: every `HostProfileRow` decoded by `ofJson` satisfies `wellFormed = true`. -/
theorem ofJson_wellFormed (j : Json) (r : HostProfileRow) (h : HostProfileRow.ofJson j = .ok r) :
    r.wellFormed = true := by
  unfold HostProfileRow.ofJson at h
  simp only [Bind.bind, Except.bind] at h
  cases hhid : reqStr j "host_id" with
  | error e => rw [hhid] at h; cases h
  | ok hid =>
    rw [hhid] at h; dsimp only at h
    split at h; · cases h
    rename_i hhid_safe
    have hhid_safe' : isSafeWord hid = true := by cases hs : isSafeWord hid <;> simp_all
    cases hlab : decodeLabels j with
    | error e => rw [hlab] at h; cases h
    | ok labels =>
      rw [hlab] at h; dsimp only at h
      cases hrep : decodeRepos j with
      | error e => rw [hrep] at h; cases h
      | ok repos =>
        rw [hrep] at h; dsimp only at h
        cases hurls : decodeRepoUrls j with
        | error e => rw [hurls] at h; cases h
        | ok repoUrls =>
          rw [hurls] at h; dsimp only at h
          cases htmpl : decodeRepoUrlTemplate j with
          | error e => rw [htmpl] at h; cases h
          | ok tmpl =>
            rw [htmpl] at h; dsimp only at h
            cases hcred : decodeCredentials repos j with
            | error e => rw [hcred] at h; cases h
            | ok creds =>
              rw [hcred] at h; dsimp only at h
              cases hlim : decodeLimits j with
              | error e => rw [hlim] at h; cases h
              | ok limits =>
                rw [hlim] at h; dsimp only at h
                cases hsnk : decodeSink j with
                | error e => rw [hsnk] at h; cases h
                | ok sink =>
                  rw [hsnk] at h; dsimp only at h
                  cases hjdg : decodeJudge j with
                  | error e => rw [hjdg] at h; cases h
                  | ok judge =>
                    rw [hjdg] at h; dsimp only at h
                    cases hua : reqStr j "updated_at" with
                    | error e => rw [hua] at h; cases h
                    | ok updatedAt =>
                      rw [hua] at h
                      simp only [Except.ok.injEq] at h
                      subst h
                      simp only [HostProfileRow.wellFormed, Bool.and_eq_true, List.all_eq_true]
                      have hlim' := decodeLimits_wellFormed j limits hlim
                      have hsnk' := decodeSink_wellFormed j sink hsnk
                      have hjdg' := decodeJudge_wellFormed j judge hjdg
                      refine ⟨⟨⟨⟨⟨⟨⟨⟨⟨hhid_safe', ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩, hlim'⟩, ?_⟩, ?_⟩
                      · simp [reqStr_ne_empty hua]
                      · unfold decodeLabels at hlab
                        split at hlab <;> try cases hlab
                        · simp
                        · exact mapStrs_ok _ _ labels hlab
                      · unfold decodeRepos at hrep
                        split at hrep <;> try cases hrep
                        · simp
                        · exact mapRepoNames_ok _ _ repos hrep
                      · intro kv hkv
                        have hkv' := decodeRepoUrls_ok j repoUrls hurls kv hkv
                        simp [hkv'.1, hkv'.2]
                      · unfold decodeRepoUrlTemplate at htmpl
                        simp only [Bind.bind, Except.bind] at htmpl
                        cases ho : optStr j "repo_url_template" with
                        | error e => rw [ho] at htmpl; cases htmpl
                        | ok ot =>
                          rw [ho] at htmpl; dsimp only at htmpl
                          cases ot with
                          | none => cases htmpl; rfl
                          | some t =>
                            by_cases hc : RepoUrl.cnt t.toList = 0
                            · simp [hc] at htmpl
                            · simp only [hc, ↓reduceIte, Except.ok.injEq] at htmpl
                              subst htmpl
                              simp [hc]
                      · unfold decodeCredentials at hcred
                        split at hcred <;> try cases hcred
                        · simp
                        · exact mapDecodeBinding_wellFormed repos _ creds hcred
                      · cases sink <;> exact hsnk'
                      · cases judge <;> exact hjdg'

/-! ## Non-vacuity witnesses -/

/-- Sample well-formed host profile using scope + OAuth login bindings (zero raw secrets). -/
def sampleHostProfile : HostProfileRow :=
  { hostId := "worker-01"
  , labels := ["linux", "x86_64"]
  , repos := ["alpha", "beta"]
  , repoUrls := [("beta", "git@forge.example:org/beta.git")]
  , repoUrlTemplate := some "git@forge.example:org/{name}.git"
  , credentials :=
      [ ⟨"api-scope", "alpha", .scope ["secret-exec", "run", "--"] ["secret-exec", "names"]⟩
      , ⟨"oauth-sub", "alpha", .login "/var/lib/lung/oauth-store"⟩ ]
  , limits := { callsPerHour := 300, httpMs := 90000, pyMs := 600000, fusePico := some 1000000000000, claimReserveGb := 8 }
  , telemetrySink := some { url := "http://127.0.0.1:8443", table := "lung.events", batchSize := 64 }
  , judge := some { model := "decisions-model", url := "http://127.0.0.1:8080/api", timeoutMs := 100000 }
  , updatedAt := "2026-11-26T00:00:00Z" }

example : sampleHostProfile.wellFormed = true := by decide

-- Canonical JSON round-trip witness:
example : HostProfileRow.ofJson sampleHostProfile.toJson = .ok sampleHostProfile := by decide

-- Fail-closed witnesses:
-- 1. Missing host_id
example : HostProfileRow.ofJson (Json.mkObj [("updated_at", Json.str "2026-11-26T00:00:00Z")]) =
    .error (.missing "host_id") := by decide
-- 2. Missing updated_at
example : HostProfileRow.ofJson (Json.mkObj [("host_id", Json.str "worker-01")]) =
    .error (.missing "updated_at") := by decide
-- 3. Raw secret key in credentials refused
example : HostProfileRow.ofJson (Json.mkObj [
    ("host_id", Json.str "worker-01"),
    ("repos", Json.arr #[Json.str "alpha"]),
    ("credentials", Json.mkObj [("k", Json.mkObj [("project", Json.str "alpha"), ("api_key", Json.str "raw")])]),
    ("updated_at", Json.str "2026-11-26T00:00:00Z")]) =
    .error (.rawSecretForbidden "credentials.k.api_key") := by decide
-- 4. Credential binding referencing an unserved project refused
example : HostProfileRow.ofJson (Json.mkObj [
    ("host_id", Json.str "worker-01"),
    ("repos", Json.arr #[Json.str "alpha"]),
    ("credentials", Json.mkObj [("k", Json.mkObj [("project", Json.str "other"), ("login", Json.mkObj [("store", Json.str "/s")])])]),
    ("updated_at", Json.str "2026-11-26T00:00:00Z")]) =
    .error (.foreignCredentialProject "k" "other") := by decide
-- 5. Zero limit refused
example : HostProfileRow.ofJson (Json.mkObj [
    ("host_id", Json.str "worker-01"),
    ("limits", Json.mkObj [("calls_per_hour", (0 : Json)), ("http_ms", (90000 : Json)), ("py_ms", (600000 : Json))]),
    ("updated_at", Json.str "2026-11-26T00:00:00Z")]) =
    .error (.nonPositiveLimit "calls_per_hour") := by decide
-- 6. Template without `{name}` refused
example : HostProfileRow.ofJson (Json.mkObj [
    ("host_id", Json.str "worker-01"),
    ("repo_url_template", Json.str "git@forge.example:org/fixed.git"),
    ("updated_at", Json.str "2026-11-26T00:00:00Z")]) =
    .error (.invalidTemplate "repo_url_template") := by decide

end LungSpec.HostProfileDb
