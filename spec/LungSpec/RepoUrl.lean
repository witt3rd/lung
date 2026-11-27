import LeanJson.Compat
/-! # LungSpec.RepoUrl: the clone URL of a project is host data (the profile's `repo_url` template)

`pool/repo-cache` used to clone `a fixed `git@<forge>:<owner>/<name>.git``: one owner was the default of a script that ships in the repository, so no one else's projects could use the pool without editing
it. The URL is now DATA of the host profile: `"repo_url": "git@forge.example:acme/{name}.git"`, a template in which `{name}` is the project name (any forge, any organisation). This module is the one place that
decides what URL a project has: `urlOf template name` replaces every `{name}` of the template with the name, and REFUSES, typed and naming the key `repo_url`, a template without `{name}` (`noPlaceholder`),
an empty name (`emptyName`) and a name that is not a plain repository name (`badName`: it must start with a letter or digit, use only letters, digits, `.`, `_` and `-`, and contain no `..`; so no `/`, no
`..` and no leading `-`). A name is data and must not escape the template. `resolve urls template name` is the decision of one project's URL: the name rule first, in every case (so an entry for a bad name
is refused too), then the project's own entry of the profile's `repo_urls` (a full clone URL, perhaps of another organisation, taken verbatim: it is data, never rewritten), else the template through `urlOf`,
else the refusal `neither`, which names BOTH keys (`repo_urls` and `repo_url`). `ofProfile` only reads the two keys out of the profile (`urlsOf`) and calls `resolve`. `message` is the line a refused clone says. `lung-work` hands the result to `pool/repo-cache` as `LUNG_REPO_URL`; the script clones that and refuses when it is unset.

Proved (each with a witness beside it): `urlOf_ok` (a template with `{name}` and a plain name give the substitution), `urlOf_noPlaceholder`, `urlOf_emptyName` and `urlOf_badName` (the refusals), `urlOf_refusal_key`
(every refusal names `repo_url`), `validName_no_slash`, `validName_not_dash` and `validName_noDots` (what a plain name is not), `mem_substL` and `urlOf_no_new_slash` (a name adds no `/` to the template: it cannot
escape it), `substL_length` and `urlOf_injective` (distinct plain names give distinct URLs under one template), `resolve_explicit_wins`, `resolve_explicit_verbatim`, `resolve_template_fallback`, `resolve_refuses_neither`, `message_neither` (it names both keys) and `resolve_name_rule`. -/
open LeanJson.Compat

namespace LungSpec.RepoUrl

/-- The profile key the template lives under, named by every refusal of the template. -/
def key : String := "repo_url"

/-- The profile key of the per-project URLs (an object from project name to a full clone URL). -/
def urlsKey : String := "repo_urls"

/-- Why a URL is refused: always about the key `repo_url`. -/
inductive Refusal where
  /-- The profile has neither a `repo_urls` entry for the project nor a `repo_url` template: both keys are named. -/
  | neither (urlsKey tmplKey : String)
  /-- The template has no `{name}`: every project would get the same URL. -/
  | noPlaceholder (key : String)
  /-- The project name is empty. -/
  | emptyName (key : String)
  /-- The project name is not a plain repository name. -/
  | badName (key : String) (name : String)
  deriving Repr, DecidableEq

/-- The key a refusal names. -/
def Refusal.key : Refusal → String
  | .neither _ k => k
  | .noPlaceholder k => k
  | .emptyName k => k
  | .badName k _ => k

/-- The placeholder of the template. -/
def ph : List Char := ['{', 'n', 'a', 'm', 'e', '}']

/-- How many `{name}` the template has. -/
def cnt : List Char → Nat
  | [] => 0
  | '{' :: 'n' :: 'a' :: 'm' :: 'e' :: '}' :: rest => cnt rest + 1
  | _ :: rest => cnt rest

/-- **The substitution**: every `{name}` of the template becomes the name. -/
def substL (n : List Char) : List Char → List Char
  | [] => []
  | '{' :: 'n' :: 'a' :: 'm' :: 'e' :: '}' :: rest => n ++ substL n rest
  | c :: rest => c :: substL n rest

/-- A character a repository name may use. -/
def okChar (c : Char) : Bool := c.isAlphanum || c == '.' || c == '_' || c == '-'

/-- No two dots in a row. -/
def noDots : List Char → Bool
  | '.' :: '.' :: _ => false
  | _ :: rest => noDots rest
  | [] => true

/-- **A plain repository name**: starts with a letter or digit, uses only letters, digits, `.`, `_`, `-`, and has no `..`. -/
def validName (n : String) : Bool :=
  match n.toList with
  | [] => false
  | c :: rest => c.isAlphanum && (c :: rest).all okChar && noDots (c :: rest)

/-- **The URL of a project**: the template with the name put in, or a typed refusal naming `repo_url`. The template is judged first, then the name. -/
def urlOf (template name : String) : Except Refusal String :=
  if cnt template.toList = 0 then .error (.noPlaceholder key)
  else if name.isEmpty then .error (.emptyName key)
  else if validName name = false then .error (.badName key name)
  else .ok (String.ofList (substL name.toList template.toList))

/-- The project's own entry among the explicit URLs: the first entry for the name, verbatim. -/
def urlFor (urls : List (String × String)) (name : String) : Option String :=
  (urls.find? (fun p => p.1 == name)).map (·.2)

/-- **The URL of a project**: the name rule first (in every case), then the project's own full URL verbatim, else the template through `urlOf`, else a refusal naming both keys. -/
def resolve (urls : List (String × String)) (template : Option String) (name : String) : Except Refusal String :=
  if validName name = false then .error (if name.isEmpty then .emptyName key else .badName key name)
  else match urlFor urls name with
  | some u => .ok u
  | none =>
    match template with
    | some t => urlOf t name
    | none => .error (.neither urlsKey key)

/-- The profile's `repo_urls` entries whose value is a string (reading the profile's JSON object; nothing is decided here). -/
def urlsOf (prof : Json) : List (String × String) :=
  match prof.getObjVal? "repo_urls" with
  | .ok Json.null => []
  | .ok o =>
    match o.getObj? with
    | .ok m => m.toList.filterMap (fun kv => (kv.2.getStr?.toOption).map (fun s => (kv.1, s)))
    | .error _ => []
  | .error _ => []

/-- **The URL a profile gives a project**: `resolve` of its `repo_urls` and its `repo_url`. -/
def ofProfile (prof : Json) (name : String) : Except Refusal String :=
  let tmpl := match prof.getObjVal? "repo_url" with
    | .ok Json.null => none
    | .ok v => v.getStr?.toOption
    | .error _ => none
  resolve (urlsOf prof) tmpl name

/-- The line a refusal says (it names the key and the host profile). -/
def message : Refusal → String
  | .neither u k => "the host profile has neither " ++ u ++ " (an object from project name to its full clone URL) nor " ++ k ++ " (the clone URL template, e.g. git@host:org/" ++ "{name}" ++ ".git) for this project"
  | .noPlaceholder k => s!"{k} in the host profile has no " ++ "{name}" ++ ", so every project would get one URL"
  | .emptyName k => s!"the project name is empty (it fills {k} in the host profile)"
  | .badName k n => s!"'{n}' is not a repository name (letters, digits, . _ -; no .. and no leading -), so it cannot fill {k} in the host profile"

/-! ## What a plain name is not -/

theorem all_okChar_no_slash (l : List Char) (h : l.all okChar = true) : '/' ∉ l := by
  intro hm
  have := List.all_eq_true.1 h '/' hm
  revert this; decide

/-- **A plain name has no `/`.** -/
theorem validName_no_slash (n : String) (h : validName n = true) : '/' ∉ n.toList := by
  unfold validName at h
  cases hl : n.toList with
  | nil => rw [hl] at h; simp at h
  | cons c rest =>
    rw [hl] at h
    simp only [Bool.and_eq_true] at h
    exact all_okChar_no_slash _ h.1.2

/-- **A plain name does not start with `-`.** -/
theorem validName_not_dash (n : String) (h : validName n = true) : n.toList.head? ≠ some '-' := by
  unfold validName at h
  cases hl : n.toList with
  | nil => rw [hl] at h; simp at h
  | cons c rest =>
    rw [hl] at h
    simp only [Bool.and_eq_true] at h
    have hc := h.1.1
    simp only [List.head?_cons, ne_eq, Option.some.injEq]
    intro hd; subst hd; revert hc; decide

/-- **A plain name has no `..`.** -/
theorem validName_noDots (n : String) (h : validName n = true) : noDots n.toList = true := by
  unfold validName at h
  cases hl : n.toList with
  | nil => rw [hl] at h; simp at h
  | cons c rest =>
    rw [hl] at h
    simp only [Bool.and_eq_true] at h
    exact h.2

/-- **A plain name is not empty.** -/
theorem validName_ne_nil (n : String) (h : validName n = true) : n.toList ≠ [] := by
  intro hl; unfold validName at h; rw [hl] at h; simp at h

/-! ## The substitution -/

/-- **A character of the result is the name's or the template's.** -/
theorem mem_substL (n : List Char) (t : List Char) (c : Char) (h : c ∈ substL n t) : c ∈ n ∨ c ∈ t := by
  induction t using substL.induct with
  | case1 => simp [substL] at h
  | case2 rest ih =>
    simp only [substL, List.mem_append] at h
    rcases h with h | h
    · exact Or.inl h
    · rcases ih h with h | h
      · exact Or.inl h
      · exact Or.inr (by simp [h])
  | case3 x rest hne ih =>
    rw [substL] at h
    · simp only [List.mem_cons] at h
      rcases h with rfl | h
      · exact Or.inr (by simp)
      · rcases ih h with h | h
        · exact Or.inl h
        · exact Or.inr (by simp [h])
    · exact hne

/-- A template character that does not open a placeholder leaves the count alone. -/
theorem cnt_cons_ne (x : Char) (rest : List Char) (hne : ∀ r : List Char, x = '{' → rest = 'n' :: 'a' :: 'm' :: 'e' :: '}' :: r → False) : cnt (x :: rest) = cnt rest := by
  rw [cnt]
  intro r h1 h2
  exact hne r h1 h2

/-- **The length of the result**: the template with no name, plus the name's length once per `{name}`. -/
theorem substL_length (n : List Char) (t : List Char) : (substL n t).length = (substL [] t).length + cnt t * n.length := by
  induction t using substL.induct with
  | case1 => simp [substL, cnt]
  | case2 rest ih =>
    simp only [substL, cnt, List.length_append, List.nil_append, Nat.add_mul, Nat.one_mul, ih]
    omega
  | case3 x rest hne ih =>
    rw [substL, cnt_cons_ne x rest hne, substL]
    · simp only [List.length_cons, ih]; omega
    · exact hne
    · exact hne

/-- **Two names in one template that give one result are the same name** (the template has a `{name}`, and the names are of one length). -/
theorem substL_inj (a b : List Char) (hl : a.length = b.length) (t : List Char) (hc : 0 < cnt t) (h : substL a t = substL b t) : a = b := by
  induction t using substL.induct with
  | case1 => simp [cnt] at hc
  | case2 rest ih =>
    simp only [substL] at h
    exact (List.append_inj h hl).1
  | case3 x rest hne ih =>
    rw [substL] at h
    · rw [substL] at h
      · exact ih (by rw [cnt_cons_ne x rest hne] at hc; exact hc) (List.cons.inj h).2
      · exact hne
    · exact hne

/-- **The substitution is injective in the name** (one template with a `{name}`, names of one length). -/
theorem substL_length_eq (a b : List Char) (t : List Char) (hc : 0 < cnt t) (h : substL a t = substL b t) : a.length = b.length := by
  have h1 := substL_length a t
  have h2 := substL_length b t
  rw [h] at h1
  have : cnt t * a.length = cnt t * b.length := by omega
  exact Nat.eq_of_mul_eq_mul_left hc this

/-! ## The URL -/

/-- **The URL is the substitution**: a template with a `{name}` and a plain name give the template with the name put in. -/
theorem urlOf_ok (t n : String) (ht : cnt t.toList ≠ 0) (hn : validName n = true) : urlOf t n = .ok (String.ofList (substL n.toList t.toList)) := by
  have hne : n.isEmpty = false := by
    cases h : n.isEmpty
    · rfl
    · exfalso; apply validName_ne_nil n hn; simpa using h
  simp [urlOf, ht, hne, hn]

/-- **A template without `{name}` is refused**, whatever the name. -/
theorem urlOf_noPlaceholder (t n : String) (h : cnt t.toList = 0) : urlOf t n = .error (.noPlaceholder key) := by
  simp [urlOf, h]

/-- **An empty name is refused** (the template has a `{name}`). -/
theorem urlOf_emptyName (t : String) (h : cnt t.toList ≠ 0) : urlOf t "" = .error (.emptyName key) := by
  simp [urlOf, h]

/-- **A name that is not plain is refused** (the template has a `{name}`, the name is not empty). -/
theorem urlOf_badName (t n : String) (h : cnt t.toList ≠ 0) (he : n.isEmpty = false) (hn : validName n = false) : urlOf t n = .error (.badName key n) := by
  simp [urlOf, h, he, hn]

/-- **Every refusal names `repo_url`.** -/
theorem urlOf_refusal_key (t n : String) (r : Refusal) (h : urlOf t n = .error r) : r.key = "repo_url" := by
  unfold urlOf at h
  split at h
  · cases h; rfl
  · split at h
    · cases h; rfl
    · split at h
      · cases h; rfl
      · cases h

/-- **A name adds no `/` to the template**: a slash in the URL is the template's own, so a name cannot escape the template. -/
theorem urlOf_no_new_slash (t n u : String) (h : urlOf t n = .ok u) (hs : '/' ∈ u.toList) : '/' ∈ t.toList := by
  unfold urlOf at h
  split at h
  · cases h
  · split at h
    · cases h
    · split at h
      · cases h
      · rename_i _ _ hv
        have hv' : validName n = true := by simpa using hv
        cases h
        rw [String.toList_ofList] at hs
        rcases mem_substL _ _ _ hs with hm | hm
        · exact absurd hm (validName_no_slash n hv')
        · exact hm

/-- **Distinct plain names give distinct URLs under one template.** -/
theorem urlOf_injective (t a b u : String) (ha : urlOf t a = .ok u) (hb : urlOf t b = .ok u) : a = b := by
  have key : ∀ x : String, urlOf t x = .ok u → 0 < cnt t.toList ∧ substL x.toList t.toList = u.toList := by
    intro x hx
    unfold urlOf at hx
    split at hx
    · cases hx
    · split at hx
      · cases hx
      · split at hx
        · cases hx
        · rename_i h1 _ _
          cases hx
          exact ⟨Nat.pos_of_ne_zero h1, by rw [String.toList_ofList]⟩
  obtain ⟨hc, h1⟩ := key a ha
  obtain ⟨_, h2⟩ := key b hb
  have h12 : substL a.toList t.toList = substL b.toList t.toList := by rw [h1, h2]
  have hl := substL_length_eq a.toList b.toList t.toList hc h12
  exact String.toList_injective (substL_inj a.toList b.toList hl t.toList hc h12)

/-! ## The profile -/

/-- **A project's own entry wins** over any template, and over no template. -/
theorem resolve_explicit_wins (urls : List (String × String)) (t : Option String) (name u : String)
    (hn : validName name = true) (h : urlFor urls name = some u) : resolve urls t name = .ok u := by
  simp [resolve, hn, h]

/-- **The entry is taken verbatim**: the result is the entry itself whatever the template, and whatever the entry contains (a `{name}` in it is not filled). -/
theorem resolve_explicit_verbatim (urls : List (String × String)) (t : String) (name u : String)
    (hn : validName name = true) (h : urlFor urls name = some u) : resolve urls (some t) name = .ok u ∧ resolve urls none name = .ok u :=
  ⟨resolve_explicit_wins urls _ name u hn h, resolve_explicit_wins urls _ name u hn h⟩

/-- **Without an entry, the template** through `urlOf`. -/
theorem resolve_template_fallback (urls : List (String × String)) (t name : String)
    (hn : validName name = true) (h : urlFor urls name = none) : resolve urls (some t) name = urlOf t name := by
  simp [resolve, hn, h]

/-- **Neither an entry nor a template is refused, naming both keys** (`repo_urls` and `repo_url`). -/
theorem resolve_refuses_neither (urls : List (String × String)) (name : String)
    (hn : validName name = true) (h : urlFor urls name = none) : resolve urls none name = .error (.neither "repo_urls" "repo_url") := by
  simp [resolve, hn, h, urlsKey, key]

/-- **The refusal's line names both keys**: each is a part of the message. -/
theorem message_neither (u k : String) : message (.neither u k) =
    "the host profile has neither " ++ u ++ " (an object from project name to its full clone URL) nor " ++ k ++ " (the clone URL template, e.g. git@host:org/" ++ "{name}" ++ ".git) for this project" := rfl

/-- **The name rule holds in every case**: a name that is not a plain name is refused, even when an entry exists for it, and whatever the template. -/
theorem resolve_name_rule (urls : List (String × String)) (t : Option String) (name : String) (hn : validName name = false) :
    ∃ r, resolve urls t name = .error r ∧ (r = .emptyName key ∨ r = .badName key name) := by
  by_cases he : name.isEmpty = true
  · exact ⟨.emptyName key, by simp [resolve, hn, he], Or.inl rfl⟩
  · exact ⟨.badName key name, by simp [resolve, hn, he], Or.inr rfl⟩

/-! ## Non-vacuity: the hypotheses can hold, and the refusals happen -/

example : urlOf "git@forge.example:acme/{name}.git" "lung" = .ok "git@forge.example:acme/lung.git" := by rfl
example : urlOf "git@h:o/{name}/{name}.git" "a.b-c_d" = .ok "git@h:o/a.b-c_d/a.b-c_d.git" := by rfl
example : urlOf "git@host:org/fixed.git" "lung" = .error (.noPlaceholder "repo_url") := by rfl
example : urlOf "git@host:org/{name}.git" "" = .error (.emptyName "repo_url") := by rfl
example : urlOf "git@host:org/{name}.git" "a/b" = .error (.badName "repo_url" "a/b") := by rfl
example : urlOf "git@host:org/{name}.git" "a..b" = .error (.badName "repo_url" "a..b") := by rfl
example : urlOf "git@host:org/{name}.git" "-rf" = .error (.badName "repo_url" "-rf") := by rfl
example : urlOf "git@host:org/{name}.git" "../x" = .error (.badName "repo_url" "../x") := by rfl
example : cnt "git@host:org/{name}.git".toList ≠ 0 := by decide
example : validName "lung" = true := by decide
example : '/' ∈ "git@host:org/{name}.git".toList := by decide
example : (urlOf "git@host:org/{name}.git" "a").toOption ≠ (urlOf "git@host:org/{name}.git" "b").toOption := by decide
example : ofProfile (Json.mkObj [("repo_url", Json.str "git@h:o/{name}.git")]) "p" = .ok "git@h:o/p.git" := by rfl
example : ofProfile (Json.mkObj [("repo_url", Json.str "git@h:o/{name}.git"), ("repo_urls", Json.mkObj [("p", Json.str "git@h:other/p.git")])]) "p" = .ok "git@h:other/p.git" := by rfl
example : ofProfile (Json.mkObj [("repo_url", Json.str "git@h:o/{name}.git"), ("repo_urls", Json.mkObj [("p", Json.str "git@h:other/p.git")])]) "q" = .ok "git@h:o/q.git" := by rfl
example : ofProfile (Json.mkObj []) "p" = .error (.neither "repo_urls" "repo_url") := by rfl
example : urlFor [("p", "u")] "p" = some "u" := by decide
example : resolve [("p", "git@h:other/p.git")] (some "git@h:o/{name}.git") "p" = .ok "git@h:other/p.git" := by rfl
example : resolve [("p", "git@h:other/{name}.git")] (some "git@h:o/{name}.git") "p" = .ok "git@h:other/{name}.git" := by rfl
example : resolve [("p", "git@h:other/{name}.git")] none "p" = .ok "git@h:other/{name}.git" := by rfl
example : resolve [("p", "u")] (some "git@h:o/{name}.git") "q" = .ok "git@h:o/q.git" := by rfl
example : resolve [] none "q" = .error (.neither "repo_urls" "repo_url") := by rfl
example : resolve [("a/b", "u")] (some "git@h:o/{name}.git") "a/b" = .error (.badName "repo_url" "a/b") := by rfl
example : resolve [("", "u")] none "" = .error (.emptyName "repo_url") := by rfl
example : resolve [("-x", "u")] none "-x" = .error (.badName "repo_url" "-x") := by rfl
example : validName "p" = true ∧ urlFor [("p", "u")] "p" = some "u" ∧ urlFor [] "q" = none := by decide
example : validName "a/b" = false := by decide
example : (Refusal.badName "repo_url" "x").key = "repo_url" := rfl

end LungSpec.RepoUrl
