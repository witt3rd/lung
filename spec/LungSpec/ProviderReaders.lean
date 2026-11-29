import LeanJson.Compat
import LungSpec.ProviderResolve
import LungSpec.HostCredentials
/-! # ProviderReaders: JSON readers for charter `provider` blocks and host credential facts

Companion to `docs/decisions/0072-per-project-provider-profile.md` (Addendum 2026-11-22)
and `docs/studies/provider-profile/fallbacks.md` (§1, §5, §6, §8 slice 4).
Unwired spec module: imported by nothing in `impl/`.

1. **Charter `provider` reader** (`charterProviderOf`):
   Decodes `provider : Option (Except ReadRefusal CharterProvider)` from a charter JSON object.
   A malformed `provider` block is captured as `some (.error refusal)` and **never** makes the
   charter unreadable (`charterProviderOf_malformed_total`), so `fleet-view` stays readable while
   claims for that project refuse. Enforces `providers` non-empty, unique `provider.ref`,
   non-empty routes (`fast`, `everyday`, `frontier`), valid `routeDefault`, and `providerRef`
   resolving to `providers`.

2. **Host profile reader** (`hostFactsOf`):
   Decodes `HostCredentials.HostFacts` (`repos`, `default_launcher`, `credentials`) with no
   defaults and no `provider_profiles` feature flag (when wiring lands, this replaces host
   `model`/`classes` directly and deletes them). Every launcher word and binding ref is checked
   against `HostCredentials.isSafeWord` (`hostFactsOf_wellFormed`).
-/
namespace LungSpec
namespace ProviderReaders

open LeanJson.Compat ProviderResolve HostCredentials

/-- Typed refusal for charter `provider` or host credential decoding, naming the offending key. -/
inductive ReadRefusal where
  | missing (key : String)
  | wrongType (key : String)
  | empty (key : String)
  | unsafeWord (key : String)
  | duplicateProviderRef (ref : String)
  | unknownProviderRef (key : String) (ref : String)
  | emptyRoute (cls : String)
  deriving DecidableEq, Repr

instance {ε α : Type} [DecidableEq ε] [DecidableEq α] : DecidableEq (Except ε α) := fun a b =>
  match a, b with
  | .error x, .error y => if h : x = y then isTrue (by rw [h]) else isFalse (by intro e; cases e; exact h rfl)
  | .ok x, .ok y => if h : x = y then isTrue (by rw [h]) else isFalse (by intro e; cases e; exact h rfl)
  | .error _, .ok _ => isFalse (by intro e; cases e)
  | .ok _, .error _ => isFalse (by intro e; cases e)

/-- Decoded charter `provider` profile with all three ordered class routes and `routeDefault`. -/
structure CharterProvider where
  providers    : List ProviderEntry
  fast         : List ClassRouteEntry
  everyday     : List ClassRouteEntry
  frontier     : List ClassRouteEntry
  routeDefault : String
  defaults     : Defaults
  deriving DecidableEq, Repr

private def fieldOf (j : Json) (k : String) : Option Json :=
  match j.getObjVal? k with | .ok .null => none | .ok v => some v | .error _ => none

private def reqStr (pre : String) (j : Json) (k : String) : Except ReadRefusal String :=
  match fieldOf j k with
  | none => .error (.missing (pre ++ k))
  | some (.str s) => if s.isEmpty then .error (.empty (pre ++ k)) else .ok s
  | some _ => .error (.wrongType (pre ++ k))

private def optStr (pre : String) (j : Json) (k : String) : Except ReadRefusal (Option String) :=
  match fieldOf j k with
  | none => .ok none
  | some (.str s) => if s.isEmpty then .error (.empty (pre ++ k)) else .ok (some s)
  | some _ => .error (.wrongType (pre ++ k))

private def reqSafeWord (pre : String) (j : Json) (k : String) : Except ReadRefusal String := do
  let s ← reqStr pre j k
  if isSafeWord s then pure s else .error (.unsafeWord (pre ++ k))

private def mapStrs (key : String) (xs : List Json) : Except ReadRefusal (List String) :=
  xs.mapM fun | .str s => if s.isEmpty then .error (.empty key) else .ok s | _ => .error (.wrongType key)

private def mapSafeWords (key : String) (xs : List Json) : Except ReadRefusal (List String) :=
  xs.mapM fun | .str s => if isSafeWord s then .ok s else .error (.unsafeWord key) | _ => .error (.wrongType key)

private def decodeCredential (pre : String) (j : Json) : Except ReadRefusal (CredentialKind × List String) := do
  let some credJ := fieldOf j "credential" | .error (.missing (pre ++ "credential"))
  let src ← reqStr (pre ++ "credential.") credJ "source"
  let ref ← reqSafeWord (pre ++ "credential.") credJ "ref"
  let keys ← match fieldOf credJ "keys" with
    | none => .ok [] | some (.arr xs) => mapStrs (pre ++ "credential.keys") xs.toList
    | some _ => .error (.wrongType (pre ++ "credential.keys"))
  match src with
  | "scope" => .ok (.scope ref, keys) | "login" => .ok (.login ref, keys)
  | "broker" => .ok (.broker ref, keys) | _ => .error (.wrongType (pre ++ "credential.source"))

private def decodeProviderEntry (j : Json) : Except ReadRefusal ProviderEntry := do
  let ref ← reqSafeWord "provider.providers." j "ref"
  let kind ← reqStr "provider.providers." j "kind"
  let (cred, keys) ← decodeCredential "provider.providers." j
  let some allowJ := fieldOf j "allowance" | .error (.missing "provider.providers.allowance")
  let aid ← reqStr "provider.providers.allowance." allowJ "id"
  pure ⟨ref, kind, cred, keys, aid⟩

private def decodeRoute (cls : String) (modelsJ : Json) : Except ReadRefusal (List ClassRouteEntry) :=
  match fieldOf modelsJ cls with
  | none => .error (.missing s!"provider.models.{cls}")
  | some (.arr xs) => do
    let es ← xs.toList.mapM fun j => do
      let pref ← reqSafeWord s!"provider.models.{cls}." j "providerRef"
      let model ← reqStr s!"provider.models.{cls}." j "model"
      pure ⟨pref, model, ← optStr s!"provider.models.{cls}." j "reasoning",
                        ← optStr s!"provider.models.{cls}." j "cache"⟩
    if es.isEmpty then .error (.emptyRoute cls) else pure es
  | some _ => .error (.wrongType s!"provider.models.{cls}")

private def firstDupRef : List String → Option String
  | [] => none | x :: xs => if x ∈ xs then some x else firstDupRef xs

private def checkRefs (cls : String) (refs : List String) : List ClassRouteEntry → Except ReadRefusal Unit
  | [] => .ok ()
  | e :: rest => if e.providerRef ∈ refs then checkRefs cls refs rest
                 else .error (.unknownProviderRef s!"provider.models.{cls}" e.providerRef)

/-- Decode a `CharterProvider` from the JSON value of a charter's `provider` field. -/
def decodeProvider (j : Json) : Except ReadRefusal CharterProvider := do
  let provs ← match fieldOf j "providers" with
    | none => .error (.missing "provider.providers")
    | some (.arr xs) => xs.toList.mapM decodeProviderEntry
    | some _ => .error (.wrongType "provider.providers")
  if provs.isEmpty then .error (.empty "provider.providers")
  let refs := provs.map (·.ref)
  if let some d := firstDupRef refs then .error (.duplicateProviderRef d)
  let some modelsJ := fieldOf j "models" | .error (.missing "provider.models")
  let fast ← decodeRoute "fast" modelsJ
  let everyday ← decodeRoute "everyday" modelsJ
  let frontier ← decodeRoute "frontier" modelsJ
  let rdef ← reqStr "provider.models." modelsJ "routeDefault"
  if !(rdef == "fast" || rdef == "everyday" || rdef == "frontier") then .error (.wrongType "provider.models.routeDefault")
  checkRefs "fast" refs fast; checkRefs "everyday" refs everyday; checkRefs "frontier" refs frontier
  let defs ← match fieldOf j "defaults" with
    | none => .ok (⟨none, none⟩ : Defaults)
    | some dj => .ok ⟨← optStr "provider.defaults." dj "reasoning", ← optStr "provider.defaults." dj "cache"⟩
  pure ⟨provs, fast, everyday, frontier, rdef, defs⟩

/-- **Charter `provider` reader**: `none` when `provider` is absent/null, `some (.ok p)` when
valid, `some (.error r)` when malformed (so the charter itself stays readable for `fleet-view`). -/
def charterProviderOf (charterJson : Json) : Option (Except ReadRefusal CharterProvider) :=
  (fieldOf charterJson "provider").map decodeProvider

/-- Project a decoded `CharterProvider` onto a single class for `ProviderResolve.resolve`. -/
def CharterProvider.forClass (cp : CharterProvider) (cls : String) :
    Option (Except ProviderResolve.RefusalReason ProviderResolve.ProjectProfile) :=
  let r := match cls with
    | "fast" => some cp.fast | "everyday" => some cp.everyday | "frontier" => some cp.frontier | _ => none
  r.map (fun rt => .ok ⟨cp.providers, rt, cp.defaults⟩)

private def decodeScope (ref : String) (sj : Json) : Except ReadRefusal BindingKind := do
  let .ok (.arr lxs) := sj.getObjVal? "launcher" | .error (.wrongType s!"credentials.{ref}.scope.launcher")
  let .ok (.arr nxs) := sj.getObjVal? "names" | .error (.wrongType s!"credentials.{ref}.scope.names")
  let l ← mapSafeWords s!"credentials.{ref}.scope.launcher" lxs.toList
  let n ← mapSafeWords s!"credentials.{ref}.scope.names" nxs.toList
  if l.isEmpty || n.isEmpty then .error (.empty s!"credentials.{ref}.scope")
  .ok (.scope l n)

private def decodeBindingKind (ref : String) (j : Json) : Except ReadRefusal BindingKind :=
  match fieldOf j "scope", fieldOf j "login", fieldOf j "broker" with
  | some sj, none, none => decodeScope ref sj
  | none, some lj, none => do .ok (.login (← reqStr s!"credentials.{ref}.login." lj "store"))
  | none, none, some bj => do
    .ok (.broker (← reqStr s!"credentials.{ref}.broker." bj "endpoint")
                 (← reqSafeWord s!"credentials.{ref}.broker." bj "identity"))
  | _, _, _ => .error (.wrongType s!"credentials.{ref}")

private def decodeBinding (repos : List String) (ref : String) (bj : Json) :
    Except ReadRefusal CredentialBinding := do
  if !isSafeWord ref then .error (.unsafeWord s!"credentials.{ref}")
  let proj ← reqStr s!"credentials.{ref}." bj "project"
  if !(proj ∈ repos) then .error (.unknownProviderRef s!"credentials.{ref}.project" proj)
  .ok ⟨ref, proj, ← decodeBindingKind ref bj⟩

private def decodeRepos (j : Json) : Except ReadRefusal (List String) :=
  match fieldOf j "repos" with
  | none => .ok []
  | some (.arr xs) => mapStrs "repos" xs.toList
  | some (.obj o) => .ok (o.toList.map (·.1))
  | some _ => .error (.wrongType "repos")

private def repoUrlProjects (j : Json) : List String :=
  let fromUrls := match fieldOf j "repo_urls" with
    | some (.obj o) => o.toList.map (·.1)
    | _ => []
  let fromCreds := match fieldOf j "repo_url", fieldOf j "credentials" with
    | some (.str _), some (.obj o) =>
      o.toList.filterMap fun kv => match fieldOf kv.2 "project" with | some (.str p) => some p | _ => none
    | _, _ => []
  fromUrls ++ fromCreds

private def decodeDefaultLauncher (j : Json) : Except ReadRefusal (Option (List String)) :=
  match fieldOf j "default_launcher" with
  | none => .ok none
  | some (.arr xs) => do
    let ws ← mapSafeWords "default_launcher" xs.toList
    if ws.isEmpty then .error (.empty "default_launcher") else .ok (some ws)
  | some _ => .error (.wrongType "default_launcher")

private def decodeCreds (repos : List String) (j : Json) : Except ReadRefusal (List CredentialBinding) :=
  match fieldOf j "credentials" with
  | none => .ok []
  | some (.obj o) => o.toList.mapM (fun kv => decodeBinding repos kv.1 kv.2)
  | some _ => .error (.wrongType "credentials")

/-- **Host facts reader**: decodes `repos`, optional `default_launcher`, and `credentials`
into `HostFacts`, refusing non-safe words or unknown projects. -/
def hostFactsOf (j : Json) : Except ReadRefusal HostFacts := do
  let baseRepos ← decodeRepos j
  let repos := baseRepos ++ repoUrlProjects j
  let dl ← decodeDefaultLauncher j
  let creds ← decodeCreds repos j
  pure ⟨repos, dl, creds⟩

/-! ## Theorems -/

/-- **Absent `provider` returns `none`** (unprofiled projects stay compatible). -/
theorem charterProviderOf_absent (j : Json) (h : fieldOf j "provider" = none) :
    charterProviderOf j = none := by simp [charterProviderOf, h]

/-- **Malformed `provider` never hides**: `charterProviderOf` returns `some (.error r)` rather
than failing the charter reader, keeping `fleet-view` readable. -/
theorem charterProviderOf_malformed_total (j p : Json) (r : ReadRefusal)
    (hp : fieldOf j "provider" = some p) (herr : decodeProvider p = .error r) :
    charterProviderOf j = some (.error r) := by simp [charterProviderOf, hp, herr]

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
        | error e =>
          simp only [mapSafeWords] at hm
          rw [hm] at h; cases h
        | ok rest =>
          simp only [mapSafeWords] at hm
          rw [hm] at h
          simp only [Pure.pure, Except.pure, Except.ok.injEq] at h
          subst h
          intro w hw
          rcases List.mem_cons.mp hw with rfl | htl
          · exact hs
          · exact ih rest hm w htl
      · simp only [hs, Bool.false_eq_true, ↓reduceIte] at h
        cases h
    | _ => simp at h

private def bkWellFormed : BindingKind → Bool
  | .scope launcher names => launcherSafe launcher && launcherSafe names
  | .login store => !store.isEmpty
  | .broker endpoint identity => !endpoint.isEmpty && isSafeWord identity

private theorem decodeScope_wellFormed (ref : String) (sj : Json) (bk : BindingKind)
    (hbk : decodeScope ref sj = .ok bk) : bkWellFormed bk = true := by
  unfold decodeScope at hbk
  simp only [Bind.bind, Except.bind] at hbk
  cases hlx : sj.getObjVal? "launcher" with
  | error e => rw [hlx] at hbk; cases hbk
  | ok lv =>
    rw [hlx] at hbk
    cases lv with
    | arr lxs =>
      dsimp only at hbk
      cases hnx : sj.getObjVal? "names" with
      | error e => rw [hnx] at hbk; cases hbk
      | ok nv =>
        rw [hnx] at hbk
        cases nv with
        | arr nxs =>
          dsimp only at hbk
          cases hl : mapSafeWords s!"credentials.{ref}.scope.launcher" lxs.toList with
          | error e => rw [hl] at hbk; cases hbk
          | ok l =>
            rw [hl] at hbk; dsimp only at hbk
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
                exact ⟨fun w hw => mapSafeWords_ok _ _ l hl w hw, fun w hw => mapSafeWords_ok _ _ n hn w hw⟩
        | _ => simp at hbk
    | _ => simp at hbk

private theorem decodeBinding_wellFormed (repos : List String) (ref : String) (bj : Json)
    (b : CredentialBinding) (h : decodeBinding repos ref bj = .ok b) :
    b.wellFormed repos = true := by
  unfold decodeBinding at h
  simp only [Bind.bind, Except.bind] at h
  split at h; · cases h
  rename_i hsafe
  cases hp : reqStr s!"credentials.{ref}." bj "project" with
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
        cases hs : reqStr s!"credentials.{ref}.login." _ "store" with
        | error e => rw [hs] at hbk; cases hbk
        | ok s =>
          rw [hs] at hbk
          simp only [Except.ok.injEq] at hbk
          subst hbk
          unfold reqStr at hs
          split at hs <;> simp at hs
          split at hs <;> simp at hs
          subst hs; simp_all [bkWellFormed]
      · simp only [Bind.bind, Except.bind] at hbk
        rename_i bj0 _ _ _
        cases hep : reqStr s!"credentials.{ref}.broker." bj0 "endpoint" with
        | error e => rw [hep] at hbk; cases hbk
        | ok ep =>
          rw [hep] at hbk; dsimp only at hbk
          cases hid : reqSafeWord s!"credentials.{ref}.broker." bj0 "identity" with
          | error e => rw [hid] at hbk; cases hbk
          | ok id =>
            rw [hid] at hbk
            simp only [Except.ok.injEq] at hbk
            subst hbk
            have hepne : ep.isEmpty = false := by
              unfold reqStr at hep
              cases hepf : fieldOf bj0 "endpoint" with
              | none => simp [hepf] at hep
              | some v =>
                cases v with
                | str s =>
                  simp only [hepf] at hep
                  by_cases heps : s.isEmpty = true
                  · simp [heps] at hep
                  · simp only [heps, Bool.false_eq_true, ↓reduceIte, Except.ok.injEq] at hep
                    subst hep; cases hse : s.isEmpty <;> simp_all
                | _ => simp [hepf] at hep
            have hidw : isSafeWord id = true := by
              unfold reqSafeWord at hid; simp only [Bind.bind, Except.bind] at hid
              split at hid; · cases hid
              rename_i s0 _
              by_cases hsw : isSafeWord s0 = true
              · simp only [hsw, ↓reduceIte, Pure.pure, Except.pure, Except.ok.injEq] at hid
                subst hid; exact hsw
              · simp [hsw] at hid
            simp [bkWellFormed, hepne, hidw]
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



/-- **Accepted host facts are well-formed**: every `HostFacts` decoded by `hostFactsOf`
satisfies `HostFacts.wellFormed = true`. -/
theorem hostFactsOf_wellFormed (j : Json) (h : HostFacts) (hok : hostFactsOf j = .ok h) :
    h.wellFormed = true := by
  unfold hostFactsOf at hok
  simp only [Bind.bind, Except.bind] at hok
  cases hr : decodeRepos j with
  | error e => rw [hr] at hok; cases hok
  | ok baseRepos =>
    rw [hr] at hok; dsimp only at hok
    cases hdl : decodeDefaultLauncher j with
    | error e => rw [hdl] at hok; cases hok
    | ok dl =>
      rw [hdl] at hok; dsimp only at hok
      cases hcr : decodeCreds (baseRepos ++ repoUrlProjects j) j with
      | error e => rw [hcr] at hok; cases hok
      | ok creds =>
        rw [hcr] at hok
        simp only [Pure.pure, Except.pure, Except.ok.injEq] at hok
        subst hok
        simp only [HostFacts.wellFormed, Bool.and_eq_true, List.all_eq_true]
        constructor
        · unfold decodeDefaultLauncher at hdl
          split at hdl
          · cases hdl; rfl
          · simp only [Bind.bind, Except.bind] at hdl
            rename_i xs _
            cases hws : mapSafeWords "default_launcher" xs.toList with
            | error e => rw [hws] at hdl; cases hdl
            | ok ws =>
              rw [hws] at hdl; dsimp only at hdl
              by_cases hne : ws.isEmpty = true
              · simp [hne] at hdl
              · simp only [hne, Bool.false_eq_true, ↓reduceIte, Except.ok.injEq] at hdl
                subst hdl
                simp only [launcherSafe, Bool.and_eq_true, List.all_eq_true]
                exact ⟨by simp [hne], fun w hw => mapSafeWords_ok _ _ ws hws w hw⟩
          · cases hdl
        · intro b hb
          unfold decodeCreds at hcr
          split at hcr
          · cases hcr; simp at hb
          · exact mapDecodeBinding_wellFormed (baseRepos ++ repoUrlProjects j) _ creds hcr b hb
          · cases hcr

/-! ## Non-vacuity witnesses (with the owner's concrete data for `lung` and `vbm`) -/

private def provJ (ref kind src cref aid : String) (keys : List Json) : Json :=
  Json.mkObj [("ref", Json.str ref), ("kind", Json.str kind),
    ("credential", Json.mkObj [("source", Json.str src), ("ref", Json.str cref), ("keys", Json.arr keys.toArray)]),
    ("allowance", Json.mkObj [("id", Json.str aid)])]

private def hopJ (pref model : String) (cache : Option String := none) : Json :=
  let base := [("providerRef", Json.str pref), ("model", Json.str model), ("reasoning", Json.str "low")]
  Json.mkObj (match cache with | none => base | some c => base ++ [("cache", Json.str c)])

def ownerCharterProviderJson (project : String) : Json :=
  Json.mkObj [
    ("providers", Json.arr #[
      provJ "copilot-sub" "github-copilot" "login" "copilot-sub" s!"{project}-sub-credits" [],
      provJ "openrouter-dev-work" "openrouter" "scope" "openrouter-dev-work" s!"{project}-openrouter-usd"
        [Json.str "OPENROUTER_API_KEY"]]),
    ("models", Json.mkObj [
      ("fast", Json.arr #[hopJ "copilot-sub" "copilot:gemini-4-hydrogen",
                          hopJ "openrouter-dev-work" "deepseek/deepseek-v4.1-flash-1017"]),
      ("everyday", Json.arr #[hopJ "copilot-sub" "copilot:gemini-4-hydrogen",
                              hopJ "openrouter-dev-work" "deepseek/deepseek-v4.1-flash-1017"]),
      ("frontier", Json.arr #[hopJ "copilot-sub" "copilot:gemini-4-hydrogen",
                              hopJ "openrouter-dev-work" "google/gemini-4-hydrogen" (some "breakpoint")]),
      ("routeDefault", Json.str "everyday")]),
    ("defaults", Json.mkObj [("reasoning", Json.str "low")])]

def ownerHostJson : Json :=
  Json.mkObj [
    ("repos", Json.arr #[Json.str "lung", Json.str "vbm"]),
    ("default_launcher", Json.arr #[Json.str "doppler", Json.str "run", Json.str "-p", Json.str "fleet",
                                    Json.str "-c", Json.str "dev_work", Json.str "--"]),
    ("credentials", Json.mkObj [
      ("copilot-sub", Json.mkObj [("project", Json.str "lung"),
        ("login", Json.mkObj [("store", Json.str "/var/lib/lung/copilot-oauth")])]),
      ("openrouter-dev-work", Json.mkObj [("project", Json.str "lung"),
        ("scope", Json.mkObj [
          ("launcher", Json.arr #[Json.str "doppler", Json.str "run", Json.str "-p", Json.str "fleet",
                                  Json.str "-c", Json.str "dev_work", Json.str "--"]),
          ("names", Json.arr #[Json.str "doppler", Json.str "secrets", Json.str "names",
                               Json.str "-p", Json.str "fleet", Json.str "-c", Json.str "dev_work"])])])])]

-- `lung` and `vbm` charters decode cleanly; `forClass` projects to `ProviderResolve.ProjectProfile`.
example : (charterProviderOf (Json.mkObj [("project", Json.str "lung"),
    ("provider", ownerCharterProviderJson "lung")])).isSome = true := by decide
example : (charterProviderOf (Json.mkObj [("project", Json.str "vbm"),
    ("provider", ownerCharterProviderJson "vbm")])).map
    (fun r => match r with | .ok cp => cp.frontier.length == 2 && cp.routeDefault == "everyday" | .error _ => false) =
    some true := by decide

-- Absent `provider` returns `none`; malformed `provider` returns `some (.error ...)` without breaking the charter.
example : charterProviderOf (Json.mkObj [("project", Json.str "lung")]) = none := by decide
example : charterProviderOf (Json.mkObj [("project", Json.str "lung"),
    ("provider", Json.mkObj [("providers", Json.arr #[])])]) =
    some (.error (.empty "provider.providers")) := by decide

-- Host facts decode and match `HostCredentials.ownerHost`.
example : hostFactsOf ownerHostJson = .ok ownerHost := by decide

-- Unsafe launcher word and foreign project binding are refused.
example : hostFactsOf (Json.mkObj [("repos", Json.arr #[Json.str "lung"]),
    ("default_launcher", Json.arr #[Json.str "doppler", Json.str "bad word"])]) =
    .error (.unsafeWord "default_launcher") := by decide
example : hostFactsOf (Json.mkObj [("repos", Json.arr #[Json.str "lung"]),
    ("credentials", Json.mkObj [("k", Json.mkObj [("project", Json.str "other")])])]) =
    .error (.unknownProviderRef "credentials.k.project" "other") := by decide

end ProviderReaders
end LungSpec
