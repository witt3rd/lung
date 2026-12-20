import LeanJson.Compat
import LungSpec.HostCredentials
import LungSpec.Money
import LungSpec.JsonRead
import LungSpec.QueueCli
import LungSpec.RegisterView
import LungSpec.RepoUrl
import LungSpec.SortCore
/-! # LungSpec.HostProfileDb: typed `lung.host_profiles` row and canonical JSON codec (decision 0080)

Slice 1 of 2 for zero-config host bootstrap: a worker host boots with only a database pointer
and credential from the secret manager; all host configuration lives in `lung.host_profiles`.
The database reader is bound by `Lung.HostProfileDb`.

1. **`HostProfileRow`**: typed representation of `lung.host_profiles`:
   - `hostId`: non-empty host identifier (`isSafeWord`)
   - `labels`: host capability/routing labels (`List String`, each non-empty)
   - `repos`: served project names (`List String`, each `RepoUrl.validName`)
   - `repoUrls`: explicit per-project clone URLs (`List (String × String)`, each key `RepoUrl.validName` and value non-empty)
   - `repoUrlTemplate`: optional clone URL template (`{name}` placeholder, checked via `RepoUrl.cnt`)
   - `credentials`: credential bindings referencing secret-manager scopes, OAuth login stores, or brokers
     (reusing `HostCredentials.CredentialBinding` — never raw secret values)
   - `limits`: machine/money protection limits (`HostLimits`: `callsPerHour`, `httpMs`, `pyMs`, `fusePico`, `claimReserveGb`, `spillBytes`)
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

open LeanJson.Compat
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
  spillBytes     : Option Nat := none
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

/-- Well-formedness of `HostLimits`: `callsPerHour`, `httpMs`, `pyMs`, any `fusePico`, and any `spillBytes` are strictly positive. -/
def HostLimits.wellFormed (l : HostLimits) : Bool :=
  0 < l.callsPerHour && 0 < l.httpMs && 0 < l.pyMs &&
  (match l.fusePico with | none => true | some f => 0 < f) &&
  (match l.spillBytes with | none => true | some s => 0 < s)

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
    ("claim_reserve_gb", (l.claimReserveGb : Json)),
    ("spill_bytes", match l.spillBytes with | none => Json.null | some n => (n : Json))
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
    let sb ← optPosNat lj "spill_bytes"
    .ok ⟨cph, hms, pms, fp, cr, sb⟩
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
              rw [hcr] at hlim; dsimp only at hlim
              cases hsb : optPosNat (Json.obj _) "spill_bytes" with
              | error e => rw [hsb] at hlim; cases hlim
              | ok sb =>
                rw [hsb] at hlim
                simp only [Except.ok.injEq] at hlim
                subst hlim
                have hp := optPosNat_pos hfp
                have hsp := optPosNat_pos hsb
                cases fp <;> cases sb <;>
                  simp [HostLimits.wellFormed, reqPosNat_pos hcph, reqPosNat_pos hhms, reqPosNat_pos hpms, hp, hsp]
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
  , limits := { callsPerHour := 300, httpMs := 90000, pyMs := 600000, fusePico := some 1000000000000, claimReserveGb := 8, spillBytes := some 16384 }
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
-- 7. Zero spill_bytes refused
example : HostProfileRow.ofJson (Json.mkObj [
    ("host_id", Json.str "worker-01"),
    ("limits", Json.mkObj [("calls_per_hour", (300 : Json)), ("http_ms", (90000 : Json)), ("py_ms", (600000 : Json)), ("spill_bytes", (0 : Json))]),
    ("updated_at", Json.str "2026-11-26T00:00:00Z")]) =
    .error (.nonPositiveLimit "spill_bytes") := by decide
-- 8. Non-numeric spill_bytes refused
example : HostProfileRow.ofJson (Json.mkObj [
    ("host_id", Json.str "worker-01"),
    ("limits", Json.mkObj [("calls_per_hour", (300 : Json)), ("http_ms", (90000 : Json)), ("py_ms", (600000 : Json)), ("spill_bytes", Json.str "big")]),
    ("updated_at", Json.str "2026-11-26T00:00:00Z")]) =
    .error (.wrongType "spill_bytes") := by decide


/-! ## DB Projection, Import Decoding, and Gateway View -/

open LungSpec.SortCore

/-- Human-readable refusal message for `HostProfileDb.Refusal`. -/
def refusalMessage : Refusal → String
  | .missing k => s!"missing {k}"
  | .wrongType k => s!"wrong type for {k}"
  | .empty k => s!"empty {k}"
  | .unsafeWord k => s!"invalid identifier in {k}"
  | .invalidRepoName k n => s!"invalid repo name in {k}: {n}"
  | .foreignCredentialProject ref proj => s!"credential {ref} references unserved project {proj}"
  | .rawSecretForbidden k => s!"raw secret forbidden at {k}"
  | .nonPositiveLimit k => s!"non-positive limit for {k}"
  | .invalidTemplate k => "invalid template in " ++ k ++ " (must contain {name})"

private def decodeRowStr (j : Json) : Except String HostProfileRow :=
  (HostProfileRow.ofJson j).mapError refusalMessage

/-- Decode JSON lines returned by `selectHostsSql`. -/
def decodeDbRows (lines : List String) : Except String (List HostProfileRow) :=
  lines.mapM fun l => Json.parse l >>= decodeRowStr

private def mergeObjFields (base : List (String × Json)) (overrides : List (String × Json)) : Json :=
  let keys := overrides.map Prod.fst
  Json.mkObj ((base.filter fun kv => !keys.contains kv.1) ++ overrides)

private def normalizeLegacyHost (j : Json) (defaultHostId : Option String := none) : Except String Json := do
  let obj ← match j with
    | .obj o => .ok o
    | _ => .error "host profile must be a JSON object"
  let kvs := obj.toList
  let mut extras : List (String × Json) := []
  if (fieldOf j "host_id").isNone then
    match fieldOf j "id", defaultHostId with
    | some v, _ => extras := extras ++ [("host_id", v)]
    | none, some hid => extras := extras ++ [("host_id", Json.str hid)]
    | none, none => pure ()
  if (fieldOf j "updated_at").isNone then
    extras := extras ++ [("updated_at", Json.str "1970-01-01T00:00:00Z")]
  match fieldOf j "repos" with
  | some (.obj ro) =>
    let keys := ro.toList.map (fun kv => Json.str kv.1)
    extras := extras ++ [("repos", Json.arr keys.toArray)]
    if (fieldOf j "repo_urls").isNone then
      let urlPairs := ro.toList.filterMap fun kv =>
        match kv.2 with
        | .str s => if s.isEmpty then none else some (kv.1, Json.str s)
        | _ => none
      extras := extras ++ [("repo_urls", Json.mkObj urlPairs)]
  | _ => pure ()
  if (fieldOf j "limits").isNone then
    let topLimitKeys := ["calls_per_hour", "http_ms", "py_ms", "fuse_pico", "claim_reserve_gb", "spill_bytes"]
    if topLimitKeys.any (fun k => (fieldOf j k).isSome) then
      let defaults : HostLimits := {}
      let cph := (fieldOf j "calls_per_hour").getD (defaults.callsPerHour : Json)
      let hms := (fieldOf j "http_ms").getD (defaults.httpMs : Json)
      let pms := (fieldOf j "py_ms").getD (defaults.pyMs : Json)
      let fp := (fieldOf j "fuse_pico").getD Json.null
      let cr := (fieldOf j "claim_reserve_gb").getD (defaults.claimReserveGb : Json)
      let sb := (fieldOf j "spill_bytes").getD Json.null
      extras := extras ++ [("limits", Json.mkObj [
        ("calls_per_hour", cph), ("http_ms", hms), ("py_ms", pms),
        ("fuse_pico", fp), ("claim_reserve_gb", cr), ("spill_bytes", sb)])]
  pure (mergeObjFields kvs extras)

/-- Decode a single host profile or multi-host JSON import document (`host.json`, array, or `{"hosts": ...}`). -/
def decodeImportDoc (raw : String) : Except String (List HostProfileRow) := do
  let j ← Json.parse raw
  let rows ← match j with
    | .arr a => a.toList.mapM fun item => normalizeLegacyHost item >>= decodeRowStr
    | .obj _ =>
      match j.getObjVal? "hosts" with
      | .ok (.arr a) => a.toList.mapM fun item => normalizeLegacyHost item >>= decodeRowStr
      | .ok (.obj o) => o.toList.mapM fun kv => normalizeLegacyHost kv.2 (some kv.1) >>= decodeRowStr
      | .ok _ => .error "hosts must be an array or object"
      | .error _ =>
        let r ← normalizeLegacyHost j >>= decodeRowStr
        .ok [r]
    | _ => .error "expected JSON object or array"
  if rows.isEmpty then .error "no host profiles in import"
  pure rows

private def sqlQuote (s : String) : String :=
  LungSpec.RegisterView.sqlQuote s

private def sqlTextArray (xs : List String) : String :=
  if xs.isEmpty then "'{}'::text[]"
  else "ARRAY[" ++ ", ".intercalate (xs.map sqlQuote) ++ "]::text[]"

private def sqlOptText : Option String → String
  | none => "null"
  | some s => sqlQuote s

private def sqlOptJson : Option Json → String
  | none => "null"
  | some j => s!"{sqlQuote j.compress}::jsonb"

/-- Common row codec. Only the administrative reader can select the base table. -/
private def selectFrom (relation : String) (hostIdOpt : Option String) : String :=
  let filter := match hostIdOpt with
    | some hid => s!" where host_id = {sqlQuote hid}"
    | none => ""
  "select json_build_object(" ++
    "'host_id', host_id, " ++
    "'labels', coalesce(to_json(labels), '[]'::json), " ++
    "'repos', coalesce(to_json(repos), '[]'::json), " ++
    "'repo_urls', repo_urls, " ++
    "'repo_url_template', repo_url_template, " ++
    "'credentials', credentials, " ++
    "'limits', limits, " ++
    "'telemetry_sink', telemetry_sink, " ++
    "'judge', judge, " ++
    "'updated_at', to_char(updated_at at time zone 'UTC', 'YYYY-MM-DD\"T\"HH24:MI:SS\"Z\"')" ++
  s!") from {relation}{filter} order by host_id asc"

def selectHostsSql := selectFrom "lung.host_profiles"

/-- No caller-selected filter. Check the claimed host against the single returned
    row using `exactHostResult`, never narrow ambiguous replies before validation. -/
def runtimeProfileSql : String := selectFrom "lung_worker.profile" none

/-- Generate transactional, idempotent SQL to upsert `HostProfileRow`s into `lung.host_profiles`. -/
def importSql (rows : List HostProfileRow) : String :=
  let stmts := rows.map fun r =>
    let repoUrlsJson := (Json.mkObj (r.repoUrls.map fun kv => (kv.1, Json.str kv.2))).compress
    let credsJson := (Json.mkObj (r.credentials.map fun b => (b.ref, bindingToJson b))).compress
    let limitsJson := (limitsToJson r.limits).compress
    let sinkOpt := r.telemetrySink.map sinkToJson
    let judgeOpt := r.judge.map judgeToJson
    s!"insert into lung.host_profiles (host_id, labels, repos, repo_urls, repo_url_template, credentials, limits, telemetry_sink, judge, updated_at) " ++
    s!"values ({sqlQuote r.hostId}, {sqlTextArray r.labels}, {sqlTextArray r.repos}, {sqlQuote repoUrlsJson}::jsonb, {sqlOptText r.repoUrlTemplate}, {sqlQuote credsJson}::jsonb, {sqlQuote limitsJson}::jsonb, {sqlOptJson sinkOpt}, {sqlOptJson judgeOpt}, now()) " ++
    "on conflict (host_id) do update set " ++
    "labels = excluded.labels, repos = excluded.repos, repo_urls = excluded.repo_urls, " ++
    "repo_url_template = excluded.repo_url_template, credentials = excluded.credentials, " ++
    "limits = excluded.limits, telemetry_sink = excluded.telemetry_sink, judge = excluded.judge, " ++
    "updated_at = now();"
  "
".intercalate (["begin;"] ++ stmts ++ ["commit;"])

/-- Order `HostProfileRow` deterministically by `hostId`. -/
def hostBefore (a b : HostProfileRow) : Bool :=
  decide (a.hostId ≤ b.hostId)

theorem hostBefore_totalPre : TotalPre hostBefore where
  trans _ _ _ hab hbc := by
    simp only [hostBefore, decide_eq_true_eq] at *
    exact Std.le_trans hab hbc
  total a b := by
    simp only [Bool.or_eq_true, hostBefore, decide_eq_true_eq]
    exact Std.le_total (a := a.hostId) (b := b.hostId)

theorem hostBefore_antisymm {a b : HostProfileRow} (h1 : hostBefore a b = true) (h2 : hostBefore b a = true) :
    a.hostId = b.hostId := by
  simp only [hostBefore, decide_eq_true_eq] at *
  exact Std.le_antisymm h1 h2

private def optStrJson : Option String → Json
  | none => Json.null
  | some s => Json.str s

/-- Render sorted host profiles into the canonical `hosts.v1` gateway JSON envelope. -/
def renderGatewayView (tenant : String) (_hostFilter : Option String) (asOfMs : Nat) (rows : List HostProfileRow) : String :=
  let sorted := sortBy hostBefore rows
  let arr := sorted.map HostProfileRow.toJson
  let env := Json.mkObj
    [ ("as_of_ms", toJson asOfMs)
    , ("data", Json.mkObj [("hosts", Json.arr arr.toArray)])
    , ("freshness", Json.str "live")
    , ("project", Json.null)
    , ("tenant", Json.str tenant)
    , ("view", Json.str "hosts.v1") ]
  env.compress

/-- Render sorted host profiles as human-readable text. -/
def renderText (rows : List HostProfileRow) : String :=
  let sorted := sortBy hostBefore rows
  let lines := if sorted.isEmpty then ["(none)"]
    else sorted.map fun r =>
      let lbls := if r.labels.isEmpty then "-" else ",".intercalate r.labels
      let rps := if r.repos.isEmpty then "-" else ",".intercalate r.repos
      s!"- {r.hostId} (labels={lbls}, repos={rps}, updated={r.updatedAt})"
  "
".intercalate (["# Host Profiles"] ++ lines)

/-! ## Pure program over ports -/

/-- Ports for `lung-queue hosts` and `lung-queue hosts import`. -/
structure Ports (m : Type → Type) where
  queryHosts : Option String → m (Except QueueCli.Err (List String))
  readFile   : String → m (Option String)
  execSql    : String → m (Except QueueCli.Err String)
  nowMs      : m Nat
  out        : String → m Unit
  errLine    : String → m Unit

/-- `lung-queue hosts [--json] [HOST_ID]`: read host profiles from Postgres and print canonical JSON or text. -/
def runHosts {m : Type → Type} [Monad m] (p : Ports m) (asJson : Bool) (hostId : Option String) (tenant : String := "default") : m Nat := do
  match ← p.queryHosts hostId with
  | .error e => do p.errLine e.message; pure e.exit
  | .ok lines =>
    match decodeDbRows lines with
    | .error msg => do p.errLine s!"lung-queue: hosts: {msg}"; pure QueueCli.exitRefused
    | .ok rows => do
      if asJson then
        let ts ← p.nowMs
        p.out (renderGatewayView tenant hostId ts rows)
      else
        p.out (renderText rows)
      pure QueueCli.exitOk

/-- `lung-queue hosts import FILE`: read `host.json` or multi-host JSON, validate, upsert transactionally, and print `hosts.v1` JSON. -/
def runImport {m : Type → Type} [Monad m] (p : Ports m) (filePath : String) (tenant : String := "default") : m Nat := do
  match ← p.readFile filePath with
  | none => do p.errLine s!"lung-queue: hosts import: cannot read {filePath}"; pure QueueCli.exitRefused
  | some raw =>
    match decodeImportDoc raw with
    | .error msg => do p.errLine s!"lung-queue: hosts import: {msg}"; pure QueueCli.exitRefused
    | .ok rows =>
      match ← p.execSql (importSql rows) with
      | .error e => do p.errLine e.message; pure e.exit
      | .ok _ => runHosts p true none tenant

/-! ## Program Theorems and Non-Vacuity Witnesses -/

inductive Seen where
  | queryHosts (hostId : Option String)
  | readFile (path : String)
  | execSql
  | nowMs
  | out (t : String)
  | errLine (t : String)
  deriving DecidableEq, Repr

def tracePorts (rows : Except QueueCli.Err (List String)) (fileText : Option String := none)
    (execRes : Except QueueCli.Err String := .ok "") (ts : Nat := 1763800000000) : Ports (StateM (List Seen)) where
  queryHosts hid := do modify (· ++ [.queryHosts hid]); pure rows
  readFile path := do modify (· ++ [.readFile path]); pure fileText
  execSql _ := do modify (· ++ [.execSql]); pure execRes
  nowMs := do modify (· ++ [.nowMs]); pure ts
  out t := modify (· ++ [.out t])
  errLine t := modify (· ++ [.errLine t])

/-- Missing file on `hosts import` exits 2 and touches no database. -/
theorem import_missing_file (path : String) :
    (runImport (tracePorts (.ok []) none) path).run [] =
      (QueueCli.exitRefused, [.readFile path, .errLine s!"lung-queue: hosts import: cannot read {path}"]) := by
  simp [runImport, tracePorts, StateT.run, bind, pure, StateT.bind, StateT.pure, modify, modifyGet, MonadStateOf.modifyGet, StateT.modifyGet]

/-- Invalid JSON on `hosts import` is refused with exit 2 before touching `execSql`. -/
theorem import_invalid_refused (path raw msg : String) (h : decodeImportDoc raw = .error msg) :
    (runImport (tracePorts (.ok []) (some raw)) path).run [] =
      (QueueCli.exitRefused, [.readFile path, .errLine s!"lung-queue: hosts import: {msg}"]) := by
  simp [runImport, h, tracePorts, StateT.run, bind, pure, StateT.bind, StateT.pure, modify, modifyGet, MonadStateOf.modifyGet, StateT.modifyGet]

/-- Unreachable database on `hosts` exits 3 (`exitUnreachable`) with nothing printed to stdout. -/
theorem hosts_unreachable (e : QueueCli.Err) (asJson : Bool) (hid : Option String) :
    (runHosts (tracePorts (.error e)) asJson hid).run [] =
      (e.exit, [.queryHosts hid, .errLine e.message]) := by
  simp [runHosts, tracePorts, StateT.run, bind, pure, StateT.bind, StateT.pure, modify, modifyGet, MonadStateOf.modifyGet, StateT.modifyGet]

/-- Determinism: permuting DB rows with distinct `hostId` produces byte-identical canonical JSON. -/
theorem render_deterministic (tenant : String) (hf : Option String) (ts : Nat) (a b : List HostProfileRow)
    (hp : a.Perm b) (hnd : (a.map (·.hostId)).Nodup) :
    renderGatewayView tenant hf ts a = renderGatewayView tenant hf ts b := by
  have hsort : sortBy hostBefore a = sortBy hostBefore b := by
    apply List.Perm.eq_of_pairwise (le := fun x y => hostBefore x y = true) _
      (sortBy_sorted hostBefore_totalPre a) (sortBy_sorted hostBefore_totalPre b)
    · exact ((sortBy_perm hostBefore a).trans hp).trans (sortBy_perm hostBefore b).symm
    · intro x y hx hy hxy hyx
      have hx' : x ∈ a := (sortBy_perm hostBefore a).mem_iff.1 hx
      have hy' : y ∈ a := hp.mem_iff.2 ((sortBy_perm hostBefore b).mem_iff.1 hy)
      have hid : x.hostId = y.hostId := hostBefore_antisymm hxy hyx
      have inj : ∀ {l : List HostProfileRow}, (l.map (·.hostId)).Nodup →
          ∀ {u v : HostProfileRow}, u ∈ l → v ∈ l → u.hostId = v.hostId → u = v := by
        intro l hl u v hu hv heq
        induction l with
        | nil => simp at hu
        | cons z zs ih =>
          rw [List.map_cons, List.nodup_cons] at hl
          rcases List.mem_cons.1 hu with hu' | hu' <;> rcases List.mem_cons.1 hv with hv' | hv'
          · rw [hu', hv']
          · exfalso; apply hl.1; rw [hu'] at heq; rw [heq]; exact List.mem_map_of_mem hv'
          · exfalso; apply hl.1; rw [hv'] at heq; rw [← heq]; exact List.mem_map_of_mem hu'
          · exact ih hl.2 hu' hv'
      exact inj hnd hx' hy' hid
  simp only [renderGatewayView, hsort]

-- Non-vacuity witnesses for program theorems:
example : (runHosts (tracePorts (.error (.unreachable "down"))) true none).run [] =
    (3, [.queryHosts none, .errLine "lung-queue: queue unreachable: down"]) :=
  hosts_unreachable (.unreachable "down") true none

example : (runImport (tracePorts (.ok []) none) "missing.json").run [] =
    (2, [.readFile "missing.json", .errLine "lung-queue: hosts import: cannot read missing.json"]) :=
  import_missing_file "missing.json" 

/-! ## Zero-config host bootstrap: DB pointer, host resolution, and profile JSON adapter (slice 3, decision 0080) -/

private def trimStr (s : String) : String :=
  String.ofList (((s.toList.dropWhile Char.isWhitespace).reverse.dropWhile Char.isWhitespace).reverse)

/-- Resolve the host identifier for zero-config DB lookup:
`LUNG_HOST` (trimmed, non-empty) wins, else the short hostname from `hostname -s`. -/
def resolveHostId (lungHost : Option String) (hostnameOut : String) : Except String String :=
  match lungHost.map trimStr |>.filter (fun s => !s.isEmpty) with
  | some h => .ok h
  | none =>
    let h := String.ofList ((trimStr hostnameOut).toList.takeWhile (· ≠ '.'))
    if h.isEmpty then .error "cannot determine host id (set LUNG_HOST or ensure hostname is non-empty)"
    else .ok h

/-- Enrollment names are not pre-existing local checkouts. Only `repo_urls`
    supplies clone sources; an empty checkout asks the worker to use its cache. -/
def cacheEntries (names : List String) : List (String × Json) :=
  names.map fun name => (name, Json.str "")

theorem cache_entry_exact (names : List String) (name : String) (path : Json) :
    (name, path) ∈ cacheEntries names ↔ name ∈ names ∧ path = Json.str "" := by
  simp only [cacheEntries, List.mem_map, Prod.mk.injEq]
  constructor
  · rintro ⟨a, ha, rfl, rfl⟩
    exact ⟨ha, rfl⟩
  · rintro ⟨h, rfl⟩
    exact ⟨name, h, rfl, rfl⟩

example : ("project", Json.str "") ∈ cacheEntries ["project"] := by simp [cacheEntries]

/-- Convert a `HostProfileRow` into the legacy `Json` shape expected by `WorkSteps` / `ServeRun` / `DispatchTickPlan`,
preserving `id`, `labels`, `repos` (object of `name -> ""` when no URL or `name -> url`), `repo_urls`, `repo_url`,
`credentials`, `calls_per_hour`, `http_ms`, `py_ms`, `fuse_pico`, `claim_reserve_gb`, `quantum`, `patience`,
`pressureCeil`, `memCeil`, `diskFloorGB`, `memFloorGB`, `sysCpuCeil`, `sysMemCeil`, `telemetry_sink`, `judge`, and `updated_at`. -/
def HostProfileRow.toRuntimeJson (r : HostProfileRow) : Json :=
  let urlMap := r.repoUrls
  let reposObj := Json.mkObj (r.repos.map fun name =>
    let u := (urlMap.find? (fun kv => kv.1 == name)).map Prod.snd |>.getD ""
    (name, Json.str u))
  let base : List (String × Json) :=
    [ ("id", Json.str r.hostId)
    , ("host_id", Json.str r.hostId)
    , ("labels", Json.arr (r.labels.map Json.str).toArray)
    , ("repos", reposObj)
    , ("repo_urls", Json.mkObj (r.repoUrls.map fun kv => (kv.1, Json.str kv.2)))
    , ("credentials", Json.mkObj (r.credentials.map fun b => (b.ref, bindingToJson b)))
    , ("calls_per_hour", (r.limits.callsPerHour : Json))
    , ("verify_rounds", (6 : Json))
    , ("model", Json.str (match r.judge with | some j => j.model | none => "default"))
    , ("http_ms", (r.limits.httpMs : Json))
    , ("py_ms", (r.limits.pyMs : Json))
    , ("claim_reserve_gb", (r.limits.claimReserveGb : Json))
    , ("quantum", (600 : Json))
    , ("patience", (120 : Json))
    , ("pressureCeil", (250 : Json))
    , ("memCeil", (750 : Json))
    , ("diskFloorGB", (20 : Json))
    , ("memFloorGB", (8 : Json))
    , ("sysCpuCeil", (1000 : Json))
    , ("sysMemCeil", (1000 : Json))
    , ("limits", limitsToJson r.limits)
    , ("updated_at", Json.str r.updatedAt) ]
  let withTmpl := match r.repoUrlTemplate with
    | none => base
    | some t => base ++ [("repo_url", Json.str t), ("repo_url_template", Json.str t)]
  let withFuse := match r.limits.fusePico with
    | none => withTmpl
    | some f => withTmpl ++ [("fuse_pico", (f : Json)), ("orchestrate_fuse_usd", Json.str (Money.toDecimal f))]
  let withSpill := match r.limits.spillBytes with
    | none => withFuse
    | some sb => withFuse ++ [("spill_bytes", (sb : Json))]
  let withSink := match r.telemetrySink with
    | none => withSpill
    | some s => withSpill ++ [("telemetry_sink", sinkToJson s)]
  let withJudge := match r.judge with
    | none => withSink
    | some j => withSink ++ [("judge", judgeToJson j)]
  Json.mkObj withJudge

/-- Fail-closed selection of a single `HostProfileRow` from `readHost` result:
returns `.error` on DB unreachable/decode error or when the host row is missing (`none`). -/
def requireHostRow (hostId : String) : Except String (Option HostProfileRow) → Except String HostProfileRow
  | .error e => .error s!"host profile DB unreachable for {hostId}: {e}"
  | .ok none => .error s!"host profile not found in lung.host_profiles for host_id={hostId}"
  | .ok (some r) => .ok r

/-- `resolveHostId` prefers `LUNG_HOST` over `hostname`. -/
theorem resolveHostId_env_wins (h out : String) (hne : (trimStr h).isEmpty = false) :
    resolveHostId (some h) out = .ok (trimStr h) := by
  simp [resolveHostId, Option.map, Option.filter, hne]

/-- `requireHostRow` fails closed when Postgres is unreachable. -/
theorem requireHostRow_unreachable (hostId err : String) :
    requireHostRow hostId (.error err) = .error s!"host profile DB unreachable for {hostId}: {err}" := rfl

/-- `requireHostRow` fails closed when the host row is missing. -/
theorem requireHostRow_missing (hostId : String) :
    requireHostRow hostId (.ok none) = .error s!"host profile not found in lung.host_profiles for host_id={hostId}" := rfl

-- Non-vacuity witnesses:
example : resolveHostId (some "worker-01") "other" = .ok "worker-01" := by decide
example : resolveHostId none "worker-02.lan\n" = .ok "worker-02" := by decide +kernel
example : resolveHostId (some "") "" = .error "cannot determine host id (set LUNG_HOST or ensure hostname is non-empty)" := by decide +kernel
example : requireHostRow "w1" (.ok none) = .error "host profile not found in lung.host_profiles for host_id=w1" := rfl
example : (sampleHostProfile.toRuntimeJson.getObjValAs? String "id") = .ok "worker-01" := by decide
example : (sampleHostProfile.toRuntimeJson.getObjValAs? Nat "calls_per_hour") = .ok 300 := by decide
example : (sampleHostProfile.toRuntimeJson.getObjValAs? Nat "spill_bytes") = .ok 16384 := by decide
example : (sampleHostProfile.toRuntimeJson.getObjValAs? Nat "quantum") = .ok 600 ∧
    (sampleHostProfile.toRuntimeJson.getObjValAs? Nat "patience") = .ok 120 ∧
    (sampleHostProfile.toRuntimeJson.getObjValAs? Nat "pressureCeil") = .ok 250 ∧
    (sampleHostProfile.toRuntimeJson.getObjValAs? Nat "memCeil") = .ok 750 ∧
    (sampleHostProfile.toRuntimeJson.getObjValAs? Nat "diskFloorGB") = .ok 20 ∧
    (sampleHostProfile.toRuntimeJson.getObjValAs? Nat "memFloorGB") = .ok 8 ∧
    (sampleHostProfile.toRuntimeJson.getObjValAs? Nat "sysCpuCeil") = .ok 1000 ∧
    (sampleHostProfile.toRuntimeJson.getObjValAs? Nat "sysMemCeil") = .ok 1000 := by decide

/-- Pure guard deciding whether `hostname -s` must be queried given `LUNG_HOST`:
`true` only when `LUNG_HOST` is `none` or whitespace-only. -/
def needsHostnameLookup (lungHost : Option String) : Bool :=
  match lungHost with
  | none => true
  | some h => (trimStr h).isEmpty

/-- `SpawnArgs` for `hostname -s` when `LUNG_HOST` is absent or whitespace-only, else `none`. -/
def hostnameArgs? (lungHost : Option String) : Option IO.Process.SpawnArgs :=
  if needsHostnameLookup lungHost then some { cmd := "hostname", args := #["-s"] } else none

/-- Resolve the host identifier from `LUNG_HOST` and an optional `hostname -s` stdout reading. -/
def resolveHostIdOpt (lungHost hostnameOut : Option String) : Except String String :=
  resolveHostId lungHost (hostnameOut.getD "")

/-- Pure decode of `readHosts` output: maps `QueueCli.Err` to `Err.message` and decodes JSON lines. -/
def decodeHostsQueryResult : Except QueueCli.Err (List String) → Except String (List HostProfileRow)
  | .error e => .error e.message
  | .ok lines => decodeDbRows lines

/-- Check the database reply, independently of the SQL filter. This cannot
    establish login authority: the database must scope the visible rows. -/
def exactHostResult (expected : String) : Except String (List HostProfileRow) → Except String (Option HostProfileRow)
  | .error e => .error e
  | .ok [] => .ok none
  | .ok [r] => if r.hostId = expected then .ok (some r) else .error "host profile identity mismatch"
  | .ok _ => .error "ambiguous host profile"

theorem exactHostResult_iff (expected : String) (rs : List HostProfileRow) (r : HostProfileRow) :
    exactHostResult expected (.ok rs) = .ok (some r) ↔ rs = [r] ∧ r.hostId = expected := by
  cases rs with
  | nil => simp [exactHostResult]
  | cons a tail => cases tail <;> simp [exactHostResult] <;> grind

/-- Pure validation + transactional SQL preparation for `upsertHosts`.
Fails closed on empty input or any row failing `HostProfileRow.ofJson ∘ HostProfileRow.toJson`. -/
def prepareUpsertSql (rows : List HostProfileRow) : Except String String :=
  if rows.isEmpty then
    .error "no host profiles to upsert"
  else
    match rows.findSome? fun r =>
      match HostProfileRow.ofJson r.toJson with
      | .error msg => some (refusalMessage msg)
      | .ok _ => none with
    | some msg => .error msg
    | none => .ok (importSql rows)

/-- Pure runtime JSON projection for `loadRuntimeProfileFromDb`. -/
def runtimeJsonResult (hostId : String) (res : Except String (Option HostProfileRow)) :
    Except String Json :=
  (requireHostRow hostId res).map HostProfileRow.toRuntimeJson

/-! ## Monadic orchestration for `Lung.HostProfileDb` (`upsertHostsM`, `writeImportJsonM`, `resolveHostIdM`, `loadRuntimeProfileFromDbM`) -/

/-- Monadic orchestration for `upsertHosts`: validates via `prepareUpsertSql` before running `execSql`. -/
def upsertHostsM {m : Type → Type} [Monad m]
    (execSql : String → m (Except String Unit))
    (rows : List HostProfileRow) : m (Except String Unit) := do
  match prepareUpsertSql rows with
  | .error msg => pure (.error msg)
  | .ok sql => execSql sql

/-- Monadic orchestration for `writeImportJson`: decodes via `decodeImportDoc` and upserts via `upsertHostsM`. -/
def writeImportJsonM {m : Type → Type} [Monad m]
    (execSql : String → m (Except String Unit))
    (rawJson : String) : m (Except String Unit) := do
  match decodeImportDoc rawJson with
  | .error msg => pure (.error msg)
  | .ok rows => upsertHostsM execSql rows

/-- Monadic `execSql` wrapper: executes a parameterized SQL runner, discarding `String` output and mapping `QueueCli.Err` via `QueueCli.Err.message`. -/
def execSqlM {m : Type → Type} [Monad m]
    (runSql : String → List (String × String) → m (Except QueueCli.Err String))
    (sql : String) : m (Except String Unit) := do
  pure (((← runSql sql []).map fun _ => ()).mapError (·.message))

/-- Monadic `runHostname` wrapper: runs `IO.Process.output` via `runProcess`, returning `stdout` or `""` if an exception is thrown. -/
def runHostnameM {m : Type → Type} {ε : Type} [Monad m] [MonadExcept ε m]
    (runProcess : IO.Process.SpawnArgs → m IO.Process.Output)
    (args : IO.Process.SpawnArgs) : m String :=
  try pure (← runProcess args).stdout catch _ => pure ""

/-- Monadic orchestration for `resolveHostId`: queries `getEnv`, optionally runs `hostname -s` via `runHostname` when `needsHostnameLookup` holds, and resolves via `resolveHostIdOpt`. -/
def resolveHostIdM {m : Type → Type} [Monad m]
    (getEnv : String → m (Option String))
    (runHostname : IO.Process.SpawnArgs → m String) : m (Except String String) := do
  let envHost ← getEnv "LUNG_HOST"
  let hostnameOut ← (hostnameArgs? envHost).mapM runHostname
  pure (resolveHostIdOpt envHost hostnameOut)

/-- Monadic orchestration for `loadRuntimeProfileFromDb`: resolves `conn` from env, resolves `hostId`, reads the host row, and projects via `runtimeJsonResult`. -/
def loadRuntimeProfileFromDbM {m : Type → Type} [Monad m] {conn : Type}
    (connFromEnvOnly : m (Except String conn))
    (resolveHost : m (Except String String))
    (readHost : conn → String → m (Except String (Option HostProfileRow))) :
    m (Except String Json) := do
  match ← connFromEnvOnly with
  | .error e => pure (.error e)
  | .ok c =>
    match ← resolveHost with
    | .error e => pure (.error e)
    | .ok hostId => runtimeJsonResult hostId <$> readHost c hostId

/-- Monadic `readHosts` orchestration: queries `ports.queryHosts` and decodes via `decodeHostsQueryResult`. -/
def readHostsM {m : Type → Type} [Functor m]
    (p : Ports m) (hostId : Option String := none) :
    m (Except String (List HostProfileRow)) :=
  decodeHostsQueryResult <$> p.queryHosts hostId

/-- Monadic `readHost` orchestration: reads the single-host list via `readHostsM` and checks `exactHostResult`. -/
def readHostM {m : Type → Type} [Functor m]
    (p : Ports m) (hostId : String) :
    m (Except String (Option HostProfileRow)) :=
  exactHostResult hostId <$> readHostsM p (some hostId)

/-- Monadic `upsertHosts` with `runSql` binding: validates via `prepareUpsertSql` and executes via `execSqlM`. -/
def upsertHostsWithM {m : Type → Type} [Monad m]
    (runSql : String → List (String × String) → m (Except QueueCli.Err String))
    (rows : List HostProfileRow) : m (Except String Unit) :=
  upsertHostsM (execSqlM runSql) rows

/-- Monadic `writeImportJson` with `runSql` binding: decodes via `decodeImportDoc` and upserts via `execSqlM`. -/
def writeImportJsonWithM {m : Type → Type} [Monad m]
    (runSql : String → List (String × String) → m (Except QueueCli.Err String))
    (rawJson : String) : m (Except String Unit) :=
  writeImportJsonM (execSqlM runSql) rawJson

/-- Monadic `resolveHostId` with raw `runProcess` binding: uses `runHostnameM runProcess` for `hostname -s`. -/
def resolveHostIdWithM {m base : Type → Type} {ε : Type} [Monad m] [MonadExcept ε m] [MonadLiftT base m]
    (getEnv : String → base (Option String))
    (runProcess : IO.Process.SpawnArgs → m IO.Process.Output) : m (Except String String) :=
  resolveHostIdM (fun k => liftM (getEnv k)) (runHostnameM runProcess)

/-- Monadic `loadRuntimeProfileFromDb` binding `connFromEnvOnly`, `getEnv`, `runProcess`, and `portsOf`. -/
def loadRuntimeProfileFromDbWithM {m base : Type → Type} {ε : Type} [Monad m] [MonadExcept ε m] [MonadLiftT base m] {conn : Type}
    (connFromEnvOnly : m (Except String conn))
    (getEnv : String → base (Option String))
    (runProcess : IO.Process.SpawnArgs → m IO.Process.Output)
    (portsOf : conn → Ports m) : m (Except String Json) :=
  loadRuntimeProfileFromDbM connFromEnvOnly (resolveHostIdWithM getEnv runProcess) (fun c => readHostM (portsOf c))

/-- `needsHostnameLookup` skips `hostname -s` whenever `LUNG_HOST` is non-empty after trimming. -/
theorem needsHostnameLookup_some_nonempty (h : String) (hne : (trimStr h).isEmpty = false) :
    needsHostnameLookup (some h) = false := by
  simp [needsHostnameLookup, hne]

/-- `needsHostnameLookup` requests `hostname -s` when `LUNG_HOST` is absent. -/
theorem needsHostnameLookup_none : needsHostnameLookup none = true := rfl

/-- `hostnameArgs?` returns `none` when `LUNG_HOST` is non-empty after trimming. -/
theorem hostnameArgs?_some_nonempty (h : String) (hne : (trimStr h).isEmpty = false) :
    hostnameArgs? (some h) = none := by
  simp [hostnameArgs?, needsHostnameLookup, hne]

/-- `prepareUpsertSql` fails closed on empty input. -/
theorem prepareUpsertSql_empty :
    prepareUpsertSql [] = .error "no host profiles to upsert" := rfl

/-- `decodeHostsQueryResult` preserves `QueueCli.Err.message` on error. -/
theorem decodeHostsQueryResult_error (e : QueueCli.Err) :
    decodeHostsQueryResult (.error e) = .error e.message := rfl

theorem exactHostResult_empty (host : String) :
    exactHostResult host (.ok []) = .ok none := rfl

/-- `runtimeJsonResult` fails closed when the host row is missing. -/
theorem runtimeJsonResult_missing (hostId : String) :
    runtimeJsonResult hostId (.ok none) =
      .error s!"host profile not found in lung.host_profiles for host_id={hostId}" := rfl

/-- `upsertHostsM` fails closed on empty input without touching SQL. -/
theorem upsertHostsM_empty_no_sql :
    (upsertHostsM (m := StateM (List String))
      (fun sql => do modify (· ++ [sql]); pure (.ok ())) []).run [] =
    (.error "no host profiles to upsert", []) := rfl

/-- `upsertHostsM` passes prepared SQL to `execSql` when validation succeeds. -/
theorem upsertHostsM_ok_runs_sql (rows : List HostProfileRow) (sql : String)
    (h : prepareUpsertSql rows = .ok sql) :
    (upsertHostsM (m := StateM (List String))
      (fun s => do modify (· ++ [s]); pure (.ok ())) rows).run [] =
    (.ok (), [sql]) := by
  simp [upsertHostsM, h, bind, pure, StateT.bind, StateT.pure, modify, modifyGet, MonadStateOf.modifyGet, StateT.modifyGet, StateT.run]

/-- `writeImportJsonM` fails closed on invalid JSON without touching SQL. -/
theorem writeImportJsonM_invalid_no_sql (rawJson msg : String)
    (h : decodeImportDoc rawJson = .error msg) :
    (writeImportJsonM (m := StateM (List String))
      (fun sql => do modify (· ++ [sql]); pure (.ok ())) rawJson).run [] =
    (.error msg, []) := by
  simp [writeImportJsonM, h, pure, StateT.pure, StateT.run]

/-- `resolveHostIdM` returns trimmed `LUNG_HOST` without spawning `hostname -s` when non-empty. -/
theorem resolveHostIdM_env_skips_hostname (h : String) (hne : (trimStr h).isEmpty = false) :
    (resolveHostIdM (m := StateM Nat)
      (fun _ => pure (some h))
      (fun _ => do modify (· + 1); pure "other")).run 0 =
    (.ok (trimStr h), 0) := by
  simp [resolveHostIdM, hostnameArgs?, needsHostnameLookup, hne, resolveHostIdOpt, resolveHostId,
    Option.mapM, Option.map, Option.filter, bind, pure, StateT.bind, StateT.pure, StateT.run]

/-- `loadRuntimeProfileFromDbM` fails closed on DB connection error without resolving host or reading rows. -/
theorem loadRuntimeProfileFromDbM_conn_error (e : String) :
    (loadRuntimeProfileFromDbM (m := StateM (List String)) (conn := Unit)
      (pure (.error e))
      (do modify (· ++ ["resolve"]); pure (.ok "w1"))
      (fun _ _ => do modify (· ++ ["read"]); pure (.ok none))).run [] =
    (.error e, []) := by
  simp [loadRuntimeProfileFromDbM, bind, pure, StateT.bind, StateT.pure, StateT.run]

/-- `loadRuntimeProfileFromDbM` fails closed on host resolution error without reading rows. -/
theorem loadRuntimeProfileFromDbM_resolve_error (e : String) :
    (loadRuntimeProfileFromDbM (m := StateM (List String)) (conn := Unit)
      (pure (.ok ()))
      (pure (.error e))
      (fun _ _ => do modify (· ++ ["read"]); pure (.ok none))).run [] =
    (.error e, []) := by
  simp [loadRuntimeProfileFromDbM, bind, pure, StateT.bind, StateT.pure, StateT.run]

/-- `loadRuntimeProfileFromDbM` fails closed when the host row is missing in `lung.host_profiles`. -/
theorem loadRuntimeProfileFromDbM_missing_row (hostId : String) :
    loadRuntimeProfileFromDbM (m := Id) (conn := Unit)
      (.ok ()) (.ok hostId) (fun _ _ => .ok none) =
    .error s!"host profile not found in lung.host_profiles for host_id={hostId}" := rfl

/-- `execSqlM` maps `QueueCli.Err` to `Err.message` on failure. -/
theorem execSqlM_error (sql : String) (e : QueueCli.Err) :
    execSqlM (m := Id) (fun _ _ => .error e) sql = .error e.message := rfl

/-- `execSqlM` discards SQL stdout and returns `()` on success, passing `[]` bind vars. -/
theorem execSqlM_ok (sql out : String) :
    (execSqlM (m := StateM (List (String × List (String × String))))
      (fun s vs => do modify (· ++ [(s, vs)]); pure (.ok out)) sql).run [] =
    (.ok (), [(sql, [])]) := by
  simp [execSqlM, Except.map, Except.mapError, bind, pure, StateT.bind, StateT.pure, modify, modifyGet, MonadStateOf.modifyGet, StateT.modifyGet, StateT.run]

/-- `runHostnameM` returns `stdout` when `runProcess` succeeds. -/
theorem runHostnameM_ok (args : IO.Process.SpawnArgs) (out : IO.Process.Output) :
    (runHostnameM (m := ExceptT String Id) (ε := String)
      (fun _ => pure out) args) = .ok out.stdout := rfl

/-- `runHostnameM` returns `""` when `runProcess` throws an exception. -/
theorem runHostnameM_catch (args : IO.Process.SpawnArgs) (err : String) :
    (runHostnameM (m := ExceptT String Id) (ε := String)
      (fun _ => throw err) args) = .ok "" := rfl

/-- `readHostsM` maps `QueueCli.Err` via `decodeHostsQueryResult` on query error. -/
theorem readHostsM_error (e : QueueCli.Err) (hid : Option String) :
    (readHostsM (tracePorts (.error e)) hid).run' [] = .error e.message := rfl

/-- `readHostM` returns `none` when no rows are returned for `hostId`. -/
theorem readHostM_empty (hostId : String) :
    (readHostM (tracePorts (.ok [])) hostId).run' [] = .ok none := rfl

/-- `upsertHostsWithM` fails closed on empty input without calling `runSql`. -/
theorem upsertHostsWithM_empty_no_sql :
    (upsertHostsWithM (m := StateM (List String))
      (fun s _ => do modify (· ++ [s]); pure (.ok "")) []).run [] =
    (.error "no host profiles to upsert", []) := rfl

/-- `writeImportJsonWithM` fails closed on invalid JSON without calling `runSql`. -/
theorem writeImportJsonWithM_invalid_no_sql (rawJson msg : String)
    (h : decodeImportDoc rawJson = .error msg) :
    (writeImportJsonWithM (m := StateM (List String))
      (fun s _ => do modify (· ++ [s]); pure (.ok "")) rawJson).run [] =
    (.error msg, []) := by
  simp [writeImportJsonWithM, writeImportJsonM, h, pure, StateT.pure, StateT.run]

/-- `resolveHostIdWithM` returns trimmed `LUNG_HOST` without spawning `hostname -s` when non-empty. -/
theorem resolveHostIdWithM_env_skips_process (h : String) (hne : (trimStr h).isEmpty = false) :
    (resolveHostIdWithM (m := StateT Nat (Except String)) (base := StateT Nat (Except String)) (ε := String)
      (fun _ => pure (some h))
      (fun _ => do modify (· + 1); pure { exitCode := 0, stdout := "other", stderr := "" })).run 0 =
    .ok (.ok (trimStr h), 0) := by
  simp [resolveHostIdWithM, resolveHostIdM, hostnameArgs?, needsHostnameLookup, hne,
    resolveHostIdOpt, resolveHostId, Option.mapM, Option.map, Option.filter,
    liftM, monadLift,
    bind, pure, StateT.bind, StateT.pure, StateT.run, Except.pure, Except.bind]

/-- `loadRuntimeProfileFromDbWithM` fails closed on DB connection error without querying env, process, or DB. -/
theorem loadRuntimeProfileFromDbWithM_conn_error (e : String) :
    (loadRuntimeProfileFromDbWithM (m := ExceptT String (StateM (List String))) (base := ExceptT String (StateM (List String))) (ε := String) (conn := Unit)
      (pure (.error e))
      (fun k => do modify (· ++ [s!"env:{k}"]); pure none)
      (fun _ => do modify (· ++ ["proc"]); pure { exitCode := 0, stdout := "", stderr := "" })
      (fun _ => {
        queryHosts := fun _ => do modify (· ++ ["query"]); pure (.ok [])
        readFile := fun _ => pure none
        execSql := fun _ => pure (.ok "")
        nowMs := pure 0
        out := fun _ => pure ()
        errLine := fun _ => pure ()
      })).run.run [] = (.ok (.error e), []) := by
  simp [loadRuntimeProfileFromDbWithM, loadRuntimeProfileFromDbM,
    bind, pure, ExceptT.bind, ExceptT.bindCont, ExceptT.pure, ExceptT.mk, ExceptT.run,
    StateT.bind, StateT.pure, StateT.run]

-- Non-vacuity witnesses for HostProfileDb boundary helpers and orchestration:
example : needsHostnameLookup (some "  worker-01  ") = false := by decide
example : needsHostnameLookup (some "   ") = true := by decide
example : prepareUpsertSql [] = .error "no host profiles to upsert" := rfl
example : (prepareUpsertSql [sampleHostProfile]).isOk = true := by decide
example : runtimeJsonResult "w1" (.ok none) =
    .error "host profile not found in lung.host_profiles for host_id=w1" := rfl
example : (runtimeJsonResult "worker-01" (.ok (some sampleHostProfile))).isOk = true := by decide
example : (upsertHostsM (m := StateM (List String))
    (fun sql => do modify (· ++ [sql]); pure (.ok ())) [sampleHostProfile]).run [] =
    (.ok (), [importSql [sampleHostProfile]]) := by rfl
example : ∀ msg, decodeImportDoc "{}" = .error msg →
    (writeImportJsonM (m := StateM (List String))
      (fun sql => do modify (· ++ [sql]); pure (.ok ())) "{}").run [] =
    (.error msg, []) :=
  fun msg h => writeImportJsonM_invalid_no_sql "{}" msg h
example : (resolveHostIdM (m := StateM Nat)
    (fun _ => pure (some "  worker-01  "))
    (fun _ => do modify (· + 1); pure "other")).run 0 =
    (.ok "worker-01", 0) := by rfl
example : (loadRuntimeProfileFromDbM (m := Id) (conn := Unit)
    (.ok ()) (.ok "worker-01") (fun _ _ => .ok (some sampleHostProfile))).isOk = true := by decide
example : execSqlM (m := Id) (fun _ _ => .error (.unreachable "down")) "select 1" =
    .error "lung-queue: queue unreachable: down" := rfl
example : execSqlM (m := Id) (fun _ _ => .ok "INSERT 0 1") "insert" = .ok () := rfl
example : runHostnameM (m := ExceptT String Id) (ε := String)
    (fun _ => pure { exitCode := 0, stdout := "chef\n", stderr := "" })
    { cmd := "hostname", args := #["-s"] } = .ok "chef\n" := rfl
example : runHostnameM (m := ExceptT String Id) (ε := String)
    (fun _ => throw "spawn failed")
    { cmd := "hostname", args := #["-s"] } = .ok "" := rfl

example : (readHostsM (tracePorts (.error (.unreachable "down"))) none).run' [] =
    .error "lung-queue: queue unreachable: down" := rfl
example : (readHostM (tracePorts (.ok [])) "worker-01").run' [] = .ok none := rfl
example : (readHostM (tracePorts (.ok [])) "worker-01").run [] =
    (.ok none, [.queryHosts (some "worker-01")]) := rfl
example : ∀ (r : HostProfileRow) (line : String), decodeDbRows [line] = .ok [r] →
    (readHostM (tracePorts (.ok [line])) r.hostId).run [] =
      (.ok (some r), [.queryHosts (some r.hostId)]) := by
  intro r line h
  simp [readHostM, readHostsM, tracePorts, decodeHostsQueryResult, h, exactHostResult,
    Functor.map, StateT.map, StateT.run, bind, pure, StateT.bind, StateT.pure,
    modify, modifyGet, MonadStateOf.modifyGet, StateT.modifyGet]
example : (upsertHostsWithM (m := StateM (List String))
    (fun s _ => do modify (· ++ [s]); pure (.ok "")) [sampleHostProfile]).run [] =
    (.ok (), [importSql [sampleHostProfile]]) := rfl
example : ∀ msg, decodeImportDoc "{}" = .error msg →
    (writeImportJsonWithM (m := StateM (List String))
      (fun s _ => do modify (· ++ [s]); pure (.ok "")) "{}").run [] =
    (.error msg, []) :=
  fun msg h => writeImportJsonWithM_invalid_no_sql "{}" msg h
example : (resolveHostIdWithM (m := ExceptT String Id) (base := Id) (ε := String)
    (fun _ => some "worker-01")
    (fun _ => throw "no spawn")).run = .ok (.ok "worker-01") := rfl
example : (loadRuntimeProfileFromDbWithM (m := ExceptT String Id) (base := Id) (ε := String) (conn := Unit)
    (pure (.ok ()))
    (fun _ => some "worker-01")
    (fun _ => throw "no spawn")
    (fun _ => {
      queryHosts := fun _ => pure (.ok [sampleHostProfile.toJson.compress])
      readFile := fun _ => pure none
      execSql := fun _ => pure (.ok "")
      nowMs := pure 0
      out := fun _ => pure ()
      errLine := fun _ => pure ()
    })).run.isOk = true := by decide

/-- Concrete `IO` `resolveHostId` binding `IO.getEnv` and `IO.Process.output`. -/
def ioResolveHostId : IO (Except String String) :=
  resolveHostIdWithM IO.getEnv IO.Process.output

/-- Concrete `IO` `loadRuntimeProfileFromDb` binding `connFromEnvOnly`, `IO.getEnv`, `IO.Process.output`, and `portsOf`. -/
def ioLoadRuntimeProfileFromDb {conn : Type}
    (connFromEnvOnly : IO (Except String conn))
    (portsOf : conn → Ports IO) : IO (Except String Json) :=
  loadRuntimeProfileFromDbWithM connFromEnvOnly IO.getEnv IO.Process.output portsOf

theorem ioResolveHostId_eq :
    ioResolveHostId = resolveHostIdWithM IO.getEnv IO.Process.output := rfl

theorem ioLoadRuntimeProfileFromDb_eq {conn : Type}
    (connFromEnvOnly : IO (Except String conn))
    (portsOf : conn → Ports IO) :
    ioLoadRuntimeProfileFromDb connFromEnvOnly portsOf =
      loadRuntimeProfileFromDbWithM connFromEnvOnly IO.getEnv IO.Process.output portsOf := rfl

-- Non-vacuity witnesses for `ioResolveHostId` and `ioLoadRuntimeProfileFromDb`:
example : ioResolveHostId = resolveHostIdWithM IO.getEnv IO.Process.output :=
  ioResolveHostId_eq

example : ioLoadRuntimeProfileFromDb (conn := Unit) (pure (.ok ())) (fun _ => {
    queryHosts := fun _ => pure (.ok [])
    readFile := fun _ => pure none
    execSql := fun _ => pure (.ok "")
    nowMs := pure 0
    out := fun _ => pure ()
    errLine := fun _ => pure ()
  }) = loadRuntimeProfileFromDbWithM (conn := Unit) (pure (.ok ())) IO.getEnv IO.Process.output (fun _ => {
    queryHosts := fun _ => pure (.ok [])
    readFile := fun _ => pure none
    execSql := fun _ => pure (.ok "")
    nowMs := pure 0
    out := fun _ => pure ()
    errLine := fun _ => pure ()
  }) :=
  ioLoadRuntimeProfileFromDb_eq _ _

end LungSpec.HostProfileDb

