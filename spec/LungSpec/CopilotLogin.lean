import Lean.Data.Json
import LungSpec.JsonBridge
/-! # The Copilot credential store and its bearer cache, as functions (glue F2c)

A Copilot login is a long-lived GitHub token exchanged on demand for a short-lived Copilot bearer (renewed five minutes before it expires) that also names the API host. `Lung.Copilot` kept the login's file
format, the profile name's rule, the host the bearer names, the reading of the token endpoint's answer, when a stored bearer is still good, what is read out of pi's store and the editor headers as I/O
code (2,000-odd expression nodes of parsing and branching). Here each is a function. The handler reads and writes the file (owner-only, written whole), asks the network for a bearer and says what it is given.

* **What a login writes, it reads back** (`login_roundtrip`): the file holds `type`, the GitHub token, the bearer and when to replace it; a file with no token, or that is not JSON, is unreadable (`readLogin_bad`).
* **A profile is a path component** (`validProfile_empty`, `validProfile_dot`, `validProfile_long`, `profileError_iff`): letters, digits, `.`, `_`, `-`; no leading dot, at most 64 characters, so a profile can never name another directory;
  a bad one is refused before any file is touched, with one message.
* **A stored bearer is used only while it is good** (`useStored_force`, `useStored_unminted`, `useStored_expired`, `useStored_iff`, `storedBearer_iff`): not when forced (after a 401), not when there is none, not when its time has come; otherwise it is, and
  no exchange is made. Whatever is minted is stored with the expiry the exchange gave (`renew_access`, `renew_expires`) and keeps the GitHub token (`renew_refresh`).
* **The exchange's answer is read exactly** (`parseMint_ok`, `parseMint_bad_json`): the token and the expiry in seconds, taken five minutes early in milliseconds; an answer that is not JSON or lacks a field is refused with the
  exchange's own words.
* **The API host is the token's** (`baseOfToken_some`, `baseFor_default`): `proxy-ep=` names it, `proxy.` becomes `api.`; a token that names none uses the individual endpoint.
* **A login never shows a token** (`shape_ignores_tokens`): what it prints depends only on whether a bearer was minted.
* **pi's GitHub token is imported read-only** (`piRefresh_ok`): the `github-copilot` entry's `refresh`, with a message for each way it is not there.

* **The store is the operator's, not the run's** (`storeDir_wins`, `storeDir_none`, `storeDir_empty`, `storeDir_indep`, `storeFileIn_compat`): `LUNG_OAUTH_DIR`, when set and non-empty, is the store directory (the profile file lies directly in it, whatever `LUNG_HOME` is); otherwise it is `<homeDir>/oauth`, as before.
* **A refresh is written beside the file** (`tmpFile_beside`): a temporary name in the same directory, unique per writer, then renamed over the old file.

What is **not** proved: that the file is owner-only and the rename is atomic (the filesystem calls), that the exchange gives a valid bearer (GitHub's), the clock (`date`). `impl/Lung/CopilotLoginCheck.lean` pins every function against
the handler code it replaced. -/
namespace LungSpec.CopilotLogin
open Lean LungSpec
open LungSpec.LeanRecords (jstr jnat jreq mkObj_get jstr_of jnat_of jreq_of)

/-- The public editor-client app id (rung and pi use the same). -/
def clientId : String := "Iv1.b507a08c87ecfe98"

/-- Editor identity the service expects. -/
def editorHeaders : String :=
  "User-Agent: GitHubCopilotChat/0.35.0\nEditor-Version: vscode/1.107.0\n" ++
  "Editor-Plugin-Version: copilot-chat/0.35.0\nCopilot-Integration-Id: vscode-chat"

/-- Per-request headers: the editor identity plus who initiated the turn and the intent. -/
def requestHeaders (agentInitiated : Bool) : String :=
  editorHeaders ++ "\nX-Initiator: " ++ (if agentInitiated then "agent" else "user") ++ "\nOpenai-Intent: conversation-edits"

/-! ### A login -/

structure Login where
  refresh : String      -- the long-lived GitHub token
  access  : String      -- the latest minted Copilot token ("" if none)
  expires : Nat         -- when `access` should be replaced (unix ms; already minus five minutes)
  deriving DecidableEq

def Login.toJson (l : Login) : Json :=
  Json.mkObj [("type", "oauth"), ("refresh", l.refresh), ("access", l.access), ("expires", l.expires)]

/-- A login from its file: the GitHub token is required, the bearer and its expiry read as empty and 0. -/
def Login.ofJson (j : Json) : Option Login :=
  ((j.getObjVal? "refresh").toOption.bind (·.getStr?.toOption)).map fun refresh =>
    { refresh, access := jstr j "access", expires := jnat j "expires" }

/-- The stored login, from the text of its file: none when it is unreadable. -/
def readLogin (text : String) : Option Login :=
  match Json.parse text with
  | .ok j => Login.ofJson j
  | .error _ => none

noncomputable def Login.keys : List String := ["type", "refresh", "access", "expires"]

/-- **What a login writes, it reads back.** -/
theorem login_roundtrip (l : Login) : Login.ofJson l.toJson = some l := by
  have get : ∀ {k : String} {v : Json}, (k, v) ∈ [("type", Json.str "oauth"), ("refresh", Json.str l.refresh), ("access", Json.str l.access), ("expires", (l.expires : Json))] →
      l.toJson.getObjVal? k = .ok v := fun hm => mkObj_get _ Login.keys rfl (by decide) hm
  have h1 : l.toJson.getObjVal? "refresh" = .ok (Json.str l.refresh) := get (by simp)
  have h2 : l.toJson.getObjVal? "access" = .ok (Json.str l.access) := get (by simp)
  have h3 : l.toJson.getObjVal? "expires" = .ok (l.expires : Json) := get (by simp)
  simp [Login.ofJson, h1, jstr_of h2, jnat_of h3, Json.getStr?, Except.toOption, pure, Except.pure]

theorem readLogin_bad (text e : String) (h : Json.parse text = .error e) : readLogin text = none := by simp [readLogin, h]

def unreadableMsg : String := "the stored login is unreadable; log in again"

/-- What a login prints: its shape, never a token. -/
def Login.shape (l : Login) : String := s!"<copilot login, access {if l.access.isEmpty then "unminted" else "minted"}>"

instance : ToString Login := ⟨Login.shape⟩

/-- **A login never shows a token**: what it prints depends only on whether a bearer was minted. -/
theorem shape_ignores_tokens (a b : Login) (h : a.access.isEmpty = b.access.isEmpty) : a.shape = b.shape := by simp [Login.shape, h]

/-- A fresh login: the GitHub token and no bearer. -/
def Login.fresh (refresh : String) : Login := { refresh, access := "", expires := 0 }

/-- The login after a bearer was minted: the new bearer and expiry, the same GitHub token. -/
def Login.renew (l : Login) (tok : String) (exp : Nat) : Login := { l with access := tok, expires := exp }

theorem renew_access (l : Login) (t : String) (e : Nat) : (l.renew t e).access = t := rfl
theorem renew_expires (l : Login) (t : String) (e : Nat) : (l.renew t e).expires = e := rfl
theorem renew_refresh (l : Login) (t : String) (e : Nat) : (l.renew t e).refresh = l.refresh := rfl

/-! ### Where it is kept, and who may name it -/

/-- A profile name is a path component: `[A-Za-z0-9._-]`, no leading `.`, at most 64. -/
def validProfile (p : String) : Bool :=
  !p.isEmpty && p.length ≤ 64 && !p.startsWith "." && p.all fun c => c.isAlphanum || c == '.' || c == '_' || c == '-'

theorem validProfile_empty : validProfile "" = false := by simp [validProfile]

theorem validProfile_dot (p : String) (h : p.startsWith "." = true) : validProfile p = false := by simp [validProfile, h]

theorem validProfile_long (p : String) (h : 64 < p.length) : validProfile p = false := by
  have : ¬ p.length ≤ 64 := by omega
  simp [validProfile, this]

def badProfileMsg : String := "bad profile name"

/-- Why a profile is refused, if it is. -/
def profileError (p : String) : Option String := if validProfile p then none else some badProfileMsg

theorem profileError_iff (p : String) : profileError p = none ↔ validProfile p = true := by
  unfold profileError
  by_cases h : validProfile p = true <;> simp [h]

/-- The lung home: `LUNG_HOME`, else `~/.lung` (`HOME`, else the working directory). -/
def homeDir (lungHome home : Option String) : String :=
  match lungHome with
  | some h => h
  | none => home.getD "." ++ "/.lung"

/-- The file of a profile's login, under `dir` or the home. -/
def storeFile (dir : String) (profile : String) : String := dir ++ "/oauth/github-copilot--" ++ profile ++ ".json"

/-- The file of a profile's login lying directly inside the store directory `dir`. -/
def storeFileIn (dir : String) (profile : String) : String := dir ++ "/github-copilot--" ++ profile ++ ".json"

/-- **The credential store's directory.** A login belongs to an operator on a host, not to a run, so its place does not follow `LUNG_HOME` (a pool run's home is its scratch):
`LUNG_OAUTH_DIR` (`oauthDir`), when it is set and non-empty, IS the store directory; otherwise it is `<lung home>/oauth`, as before. -/
def storeDir (oauthDir lungHome home : Option String) : String :=
  match oauthDir with
  | some d => if d.isEmpty then homeDir lungHome home ++ "/oauth" else d
  | none => homeDir lungHome home ++ "/oauth"

/-- The file of a profile's login: in `dir` when one is given (a test's), else in `storeDir`. -/
def loginFile (dir oauthDir lungHome home : Option String) (profile : String) : Except String String :=
  match profileError profile with
  | some e => .error e
  | none => .ok (storeFileIn (dir.getD (storeDir oauthDir lungHome home)) profile)

/-- **A non-empty `LUNG_OAUTH_DIR` is the store**, whatever `LUNG_HOME` and `HOME` are. -/
theorem storeDir_wins (d : String) (hd : d.isEmpty = false) (lungHome home : Option String) : storeDir (some d) lungHome home = d := by
  simp [storeDir, hd]

/-- **Compatibility, unset**: without `LUNG_OAUTH_DIR` the store is today's, `<homeDir>/oauth`. -/
theorem storeDir_none (lungHome home : Option String) : storeDir none lungHome home = homeDir lungHome home ++ "/oauth" := rfl

/-- **Compatibility, empty**: an empty `LUNG_OAUTH_DIR` is as good as none. -/
theorem storeDir_empty (lungHome home : Option String) : storeDir (some "") lungHome home = homeDir lungHome home ++ "/oauth" := by
  simp [storeDir]

/-- **With `LUNG_OAUTH_DIR` given, `LUNG_HOME` and `HOME` do not matter.** -/
theorem storeDir_indep (d : String) (hd : d.isEmpty = false) (h1 h2 u1 u2 : Option String) : storeDir (some d) h1 u1 = storeDir (some d) h2 u2 := by
  rw [storeDir_wins d hd, storeDir_wins d hd]

/-- **Compatibility, the file**: with no (or an empty) `LUNG_OAUTH_DIR` a login lies where `storeFile` of the home put it. -/
theorem storeFileIn_compat (o lungHome home : Option String) (p : String) (h : o = none ∨ o = some "") :
    storeFileIn (storeDir o lungHome home) p = storeFile (homeDir lungHome home) p := by
  rcases h with rfl | rfl <;> simp [storeDir, storeFileIn, storeFile, String.append_assoc]

/-- With no explicit directory, a login lies in the store directory. -/
theorem loginFile_none (o h u : Option String) (p : String) (hp : validProfile p = true) : loginFile none o h u p = .ok (storeFileIn (storeDir o h u) p) := by
  simp [loginFile, profileError, hp]

/-- A bad profile names no file. -/
theorem loginFile_bad (d o h u : Option String) (p : String) (hp : validProfile p = false) : loginFile d o h u p = .error badProfileMsg := by
  simp [loginFile, profileError, hp]

/-- Non-vacuity: a non-empty `LUNG_OAUTH_DIR` wins over a home that is set. -/
example : storeDir (some "/o") (some "/h") (some "/u") = "/o" := by decide
/-- Non-vacuity: unset and empty give the old directory. -/
example : storeDir none (some "/h") (some "/u") = "/h/oauth" ∧ storeDir (some "") (some "/h") (some "/u") = "/h/oauth" ∧ storeDir none none (some "/u") = "/u/.lung/oauth" := by decide
/-- Non-vacuity: the result does not move with `LUNG_HOME`. -/
example : storeDir (some "/o") (some "/a") none = storeDir (some "/o") none (some "/b") := by decide
/-- Non-vacuity: the old file and the new one are the same path. -/
example : loginFile none (some "/o") (some "/h") none "p" = .ok "/o/github-copilot--p.json" := by
  rw [loginFile_none _ _ _ _ (by simp [validProfile]; decide)]; rfl
example : loginFile none (some "/o") (some "/h") none "../x" = .error badProfileMsg := by
  rw [loginFile_bad _ _ _ _ _ (by simp [validProfile])]
example : storeFileIn (storeDir none (some "/h") none) "p" = storeFile "/h" "p" := by decide

/-! ### Writing it whole -/

/-- The temporary name a writer uses: beside the file (the same directory, so the rename is one atomic step), and unique to the writer (`pid`, `nonce`), so two writers never share a temporary file. -/
def tmpFile (path : String) (pid nonce : Nat) : String := path ++ ".tmp-" ++ toString pid ++ "-" ++ toString nonce

/-- **A temporary file lies beside the file it replaces** (the same directory: its name is the file's path and a suffix) **and is never that file** (it is longer). -/
theorem tmpFile_beside (path : String) (pid nonce : Nat) : tmpFile path pid nonce = path ++ (".tmp-" ++ toString pid ++ "-" ++ toString nonce) ∧ path.length < (tmpFile path pid nonce).length := by
  have h5 : (".tmp-").length = 5 := by decide
  refine ⟨by simp [tmpFile, String.append_assoc], ?_⟩
  have h1 : ("-").length = 1 := by decide
  simp [tmpFile, String.length_append, h5, h1]
  omega

example : tmpFile "/o/a.json" 7 9 = "/o/a.json.tmp-7-9" := by decide

/-! ### The bearer -/

/-- Unix time in ms, from `date +%s%3N`'s output (0 when it is not a number). -/
def parseNow (out : String) : Nat := out.trimAscii.toNat?.getD 0

def defaultBase : String := "https://api.individual.githubcopilot.com"

/-- `https://api.<tier>.githubcopilot.com` from the token's `proxy-ep`. -/
def baseOfToken (tok : String) : Option String :=
  (tok.splitOn "proxy-ep=").drop 1 |>.head?.bind fun rest =>
    let host := (rest.splitOn ";").head!
    if host.isEmpty then none
    else some ("https://" ++ (if host.startsWith "proxy." then "api." ++ (host.drop 6).toString else host))

/-- The API host a bearer names, else the individual endpoint. -/
def baseFor (tok : String) : String := (baseOfToken tok).getD defaultBase

theorem baseFor_default (tok : String) (h : baseOfToken tok = none) : baseFor tok = defaultBase := by simp [baseFor, h]

theorem baseOfToken_some (tok b : String) (h : baseOfToken tok = some b) : baseFor tok = b := by simp [baseFor, h]

/-- Is the stored bearer good: not forced, one was minted, and its time has not come. -/
def useStored (force : Bool) (l : Login) (now : Nat) : Bool := !force && !l.access.isEmpty && decide (now < l.expires)

theorem useStored_force (l : Login) (n : Nat) : useStored true l n = false := by simp [useStored]
theorem useStored_unminted (f : Bool) (l : Login) (n : Nat) (h : l.access = "") : useStored f l n = false := by simp [useStored, h]
theorem useStored_expired (f : Bool) (l : Login) (n : Nat) (h : l.expires ≤ n) : useStored f l n = false := by
  have : ¬ n < l.expires := by omega
  simp [useStored, this]

theorem useStored_iff (f : Bool) (l : Login) (n : Nat) : useStored f l n = true ↔ f = false ∧ l.access.isEmpty = false ∧ n < l.expires := by
  simp [useStored, and_assoc]

/-- The stored bearer, when it is good. -/
def storedBearer (force : Bool) (l : Login) (now : Nat) : Option String := if useStored force l now then some l.access else none

theorem storedBearer_iff (f : Bool) (l : Login) (n : Nat) (t : String) : storedBearer f l n = some t ↔ useStored f l n = true ∧ l.access = t := by
  unfold storedBearer
  by_cases h : useStored f l n = true <;> simp [h, eq_comm]

/-- Read the token endpoint's answer: the Copilot token and when to replace it (five minutes before it expires). -/
def parseMint (body : String) : Except String (String × Nat) :=
  match Json.parse body with
  | .error _ => .error "copilot token exchange: bad response"
  | .ok j =>
    match (j.getObjVal? "token").bind (·.getStr?), (j.getObjVal? "expires_at").bind (·.getNat?) with
    | .ok t, .ok exp => .ok (t, exp * 1000 - 5 * 60 * 1000)
    | _, _ => .error "copilot token exchange: unexpected fields"

theorem parseMint_bad_json (body e : String) (h : Json.parse body = .error e) : parseMint body = .error "copilot token exchange: bad response" := by
  simp [parseMint, h]

theorem parseMint_ok (body : String) (j : Json) (t : String) (exp : Nat) (hp : Json.parse body = .ok j) (ht : j.getObjVal? "token" = .ok (Json.str t))
    (he : j.getObjVal? "expires_at" = .ok (exp : Json)) : parseMint body = .ok (t, exp * 1000 - 5 * 60 * 1000) := by
  simp [parseMint, hp, ht, he, Json.getStr?, LeanRecords.getNat_coe, pure, Except.pure, Except.bind]

/-! ### pi's store -/

/-- The GitHub token in pi's `auth.json` (`github-copilot` → `refresh`), or why it is not there. -/
def piRefresh (text : String) : Except String String :=
  match Json.parse text with
  | .error _ => .error "pi's auth.json is unreadable"
  | .ok j =>
    match (j.getObjVal? "github-copilot").toOption with
    | none => .error "pi has no github-copilot login"
    | some c =>
      match (c.getObjVal? "refresh").bind (·.getStr?) with
      | .ok r => .ok r
      | .error _ => .error "pi's github-copilot login has no refresh token"

theorem piRefresh_ok (text : String) (j c : Json) (r : String) (hp : Json.parse text = .ok j) (hc : j.getObjVal? "github-copilot" = .ok c)
    (hr : c.getObjVal? "refresh" = .ok (Json.str r)) : piRefresh text = .ok r := by
  simp [piRefresh, hp, hc, hr, Json.getStr?, Except.toOption, pure, Except.pure, Except.bind]

end LungSpec.CopilotLogin
