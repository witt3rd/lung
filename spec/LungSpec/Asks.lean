import Lean.Data.Json
import LungSpec.Records
/-! # The ask ledger: where asks come from and what a status note does, as functions (glue D2a: the last of `Ledger`'s deciding code)

The chief reads asks from a ledger and writes status back to it (`docs/decisions/0005-fleet-model.md`). `Ledger.Backend` decided five things in I/O code: which backend
`LUNG_LEDGER` names (`ofEnv`), how an ask is read from a file or from a GitHub sub-issue and out of an issue body (`Ask.ofJson`, `parseBody`, `list`), in what order the
open asks come, what a note is on each backend (`note`) and what a decision request is (`decision`). Here each is a function. The handler reads the directory, runs `gh`
and performs the effects it is given; it decides nothing.

* **The environment names the backend and nothing else does** (`parseEnv_none`, `parseEnv_file`, `parseEnv_other`, `parseEnv_gh`): `file:DIR` is the offline backend, `gh:OWNER/REPO#N`
  the GitHub one with writes on exactly when `LUNG_LEDGER_WRITE` is set; a line that is neither is no ledger.
* **The listing is the open asks, in issue order** (`fileAsks_open`, `fileAsks_sorted`, `mem_fileAsks`): a file that is not JSON, or has no issue number, or is closed, is skipped; the
  files are read by name, so two asks of one number are listed in the order of their file names. A GitHub listing is the open sub-issues in the order the API gave them
  (`ghAsks_open`, `mem_ghAsks`, `ghAsks_refused`: an answer that is not JSON is an error, never an empty list).
* **A write reaches GitHub only when writes are on** (`note_posts_need_writes`, `decision_posts_need_writes`, `note_off_quiet`, `decision_off_quiet`): with writes off a note or a decision request
  makes no call, it says what it would have done on stderr. A decision request is a comment and then the label, in this order (`decision_on`); the file backend never calls `gh`
  (`file_never_gh`) and `gh` never writes a file (`gh_never_files`).
* **What an ask writes, it reads back** (`ask_roundtrip`).
* **A write `gh` refuses is a report, not a failure** (`ghFailureLine_states`): the ledger is a reference, so a status note or a decision request that `gh`
  refuses (a missing label, no network) is said on stderr with `gh`'s own words (`ghFailureLine` around `ghFailure`) and the agent carries on.
  A **read** that `gh` refuses is still the call's failure: the chief must not work a charter it could not read.

What is **not** proved: that the handler reads every file the spec names and performs the effects in the order of the fields (one `if let` per field); the wording of `gh`'s own
failure is the spec's (`ghFailure`) but that `gh` fails exactly when its exit code says so is the process boundary's. `impl/Lung/AsksCheck.lean` pins every function against the handler
code it replaced. -/
namespace LungSpec.Asks
open Lean LungSpec
open LungSpec.Records (mkObj_get jstr_of jreq_of)

/-! ### An ask -/

structure Ask where
  issue    : Nat
  title    : String
  intent   : String
  doneWhen : String
  open_    : Bool := true
  deriving Inhabited, DecidableEq

def Ask.toJson (a : Ask) : Json :=
  Json.mkObj [("issue", a.issue), ("title", a.title), ("intent", a.intent), ("done_when", a.doneWhen), ("open", a.open_)]

/-- An ask from the offline backend's JSON: the number is required, the other fields read as empty, the ask as open. -/
def Ask.ofJson (j : Json) : Option Ask :=
  (jreq j "issue").map fun n =>
    { issue := n, title := jstr j "title", intent := jstr j "intent", doneWhen := jstr j "done_when",
      open_ := ((j.getObjVal? "open").toOption.bind (·.getBool?.toOption)).getD true }

def Ask.keys : List String := ["issue", "title", "intent", "done_when", "open"]

/-- **What an ask writes, it reads back.** -/
theorem ask_roundtrip (a : Ask) : Ask.ofJson a.toJson = some a := by
  have get : ∀ {k : String} {v : Json}, (k, v) ∈ [("issue", (a.issue : Json)), ("title", Json.str a.title), ("intent", Json.str a.intent),
      ("done_when", Json.str a.doneWhen), ("open", Json.bool a.open_)] → a.toJson.getObjVal? k = .ok v :=
    fun hm => mkObj_get _ Ask.keys rfl (by decide) hm
  have h0 : a.toJson.getObjVal? "issue" = .ok (a.issue : Json) := get (by simp)
  have h1 : a.toJson.getObjVal? "title" = .ok (Json.str a.title) := get (by simp)
  have h2 : a.toJson.getObjVal? "intent" = .ok (Json.str a.intent) := get (by simp)
  have h3 : a.toJson.getObjVal? "done_when" = .ok (Json.str a.doneWhen) := get (by simp)
  have h4 : a.toJson.getObjVal? "open" = .ok (Json.bool a.open_) := get (by simp)
  simp only [Ask.ofJson, jreq_of h0, jstr_of h1, jstr_of h2, jstr_of h3, h4, Option.map_some]
  simp [Json.getBool?, Except.toOption, pure, Except.pure]

/-- Pull `## Intent` and `Done when:` out of an issue body (the charter convention): the first non-empty line under the heading is the intent, the line starting
`Done when:` is the criterion. Missing pieces stay empty, never guessed. -/
def parseBody (body : String) : String × String :=
  let ls := body.splitOn "\n"
  let after := (ls.dropWhile fun l => !(l.trimAscii.toString.startsWith "## Intent")).drop 1
  let intent := ((after.filter fun l => !l.trimAscii.isEmpty && !l.trimAscii.toString.startsWith "Done when:").head?).getD ""
  let done := ((ls.filter fun l => l.trimAscii.toString.startsWith "Done when:").head?).getD ""
  (intent.trimAscii.toString, (done.trimAscii.toString.drop 10).trimAscii.toString)

/-- A sub-issue of the charter, as the GitHub API answers it: the open ones, with the Intent and Done when of their body. -/
def subIssue (i : Json) : Option Ask := do
  let n ← jreq i "number"
  let st := ((i.getObjVal? "state").toOption.bind (·.getStr?.toOption)).getD "open"
  guard (st == "open")
  let (intent, done) := parseBody (jstr i "body")
  pure { issue := n, title := jstr i "title", intent, doneWhen := done }

theorem subIssue_open (i : Json) (a : Ask) (h : subIssue i = some a) : a.open_ = true := by
  unfold subIssue at h
  simp only [bind, Option.bind_eq_some_iff, pure, guard] at h
  obtain ⟨_, _, h⟩ := h
  split at h <;> simp_all [failure]
  subst h; rfl

/-! ### Which backend -/

/-- Where asks live and where status goes. -/
inductive Target
  | file (dir : String)
  | gh (repo : String) (charter : Nat) (write : Bool)

/-- `LUNG_LEDGER` (and whether `LUNG_LEDGER_WRITE` is set): `file:DIR`, or `gh:OWNER/REPO#CHARTER` with a number after the `#`; anything else is no ledger. -/
def parseEnv (spec write : Option String) : Option Target :=
  match spec with
  | none => none
  | some s =>
    if s.startsWith "file:" then some (.file (s.drop 5).toString)
    else if s.startsWith "gh:" then
      match ((s.drop 3).toString).splitOn "#" with
      | [repo, n] => n.toNat?.map fun c => .gh repo c write.isSome
      | _ => none
    else none

theorem parseEnv_none (w : Option String) : parseEnv none w = none := rfl

theorem parseEnv_file (s : String) (w : Option String) (h : s.startsWith "file:" = true) :
    parseEnv (some s) w = some (.file (s.drop 5).toString) := by
  simp [parseEnv, h]

theorem parseEnv_other (s : String) (w : Option String) (h1 : s.startsWith "file:" = false) (h2 : s.startsWith "gh:" = false) :
    parseEnv (some s) w = none := by
  simp [parseEnv, h1, h2]

/-- A GitHub ledger came from a `gh:` line, and writes are on exactly when `LUNG_LEDGER_WRITE` was set. -/
theorem parseEnv_gh (s : String) (w : Option String) (r : String) (c : Nat) (wr : Bool) (h : parseEnv (some s) w = some (.gh r c wr)) :
    s.startsWith "gh:" = true ∧ s.startsWith "file:" = false ∧ wr = w.isSome := by
  unfold parseEnv at h
  by_cases h1 : s.startsWith "file:" = true
  · simp [h1] at h
  · have h1' : s.startsWith "file:" = false := by simpa using h1
    by_cases h2 : s.startsWith "gh:" = true
    · simp only [h1', h2, Bool.false_eq_true, ite_false, ite_true] at h
      refine ⟨h2, h1', ?_⟩
      split at h
      · simp only [Option.map_eq_some_iff] at h
        obtain ⟨_, _, h⟩ := h
        simp_all
      · simp at h
    · simp [h1', show s.startsWith "gh:" = false by simpa using h2] at h

/-! ### What listing needs from the world, and what it makes of it -/

/-- What the handler fetches to list: the files of a directory (their names and texts), or the stdout of a `gh` call. -/
structure Reads where
  dir : Option String := none
  gh  : Option (List String) := none

def Target.reads : Target → Reads
  | .file dir => { dir := some (dir ++ "/asks") }
  | .gh repo charter _ => { gh := some ["api", s!"repos/{repo}/issues/{charter}/sub_issues", "--paginate"] }

/-- The open asks of a directory's files, in issue order. The files are taken in name order, and the sort is stable. -/
def fileAsks (files : List (String × String)) : Array Ask :=
  let byName := files.mergeSort fun a b => decide (a.1 ≤ b.1)
  let found := byName.filterMap fun f =>
    match (Json.parse f.2).toOption.bind Ask.ofJson with
    | some a => if a.open_ then some a else none
    | none => none
  (found.mergeSort fun a b => decide (a.issue ≤ b.issue)).toArray

theorem fileAsks_open (fs : List (String × String)) : ∀ a ∈ (fileAsks fs).toList, a.open_ = true := by
  intro a ha
  simp only [fileAsks, List.mem_mergeSort, List.mem_filterMap] at ha
  obtain ⟨f, _, h⟩ := ha
  split at h
  · split at h
    · simp_all
    · simp at h
  · simp at h

theorem fileAsks_sorted (fs : List (String × String)) : (fileAsks fs).toList.Pairwise (fun a b => a.issue ≤ b.issue) := by
  have := List.pairwise_mergeSort (le := fun a b : Ask => decide (a.issue ≤ b.issue))
    (fun a b c h1 h2 => by simp at *; omega) (fun a b => by simp; omega)
    ((fs.mergeSort fun a b => decide (a.1 ≤ b.1)).filterMap fun f =>
      match (Json.parse f.2).toOption.bind Ask.ofJson with
      | some a => if a.open_ then some a else none
      | none => none)
  simpa [fileAsks] using this

/-- **A file's ask is listed exactly when it parses and is open.** -/
theorem mem_fileAsks (fs : List (String × String)) (a : Ask) :
    a ∈ (fileAsks fs).toList ↔ ∃ f ∈ fs, (Json.parse f.2).toOption.bind Ask.ofJson = some a ∧ a.open_ = true := by
  simp only [fileAsks, List.mem_mergeSort, List.mem_filterMap]
  constructor
  · rintro ⟨f, hf, h⟩
    refine ⟨f, hf, ?_⟩
    split at h
    · rename_i b hb
      split at h
      · simp at h; subst h; exact ⟨hb, by assumption⟩
      · simp at h
    · simp at h
  · rintro ⟨f, hf, h, ho⟩
    exact ⟨f, hf, by simp [h, ho]⟩

/-- The open sub-issues of the charter, in the order the API gave them. An answer that is not JSON is an error; JSON that is not a list is no asks. -/
def ghAsks (body : String) : Except String (Array Ask) := do
  let j ← Json.parse body
  pure (((j.getArr?.toOption).getD #[]).filterMap subIssue)

theorem ghAsks_refused (body e : String) (h : Json.parse body = .error e) : ghAsks body = .error e := by
  simp [ghAsks, h, bind, Except.bind]

theorem ghAsks_open (body : String) (as : Array Ask) (h : ghAsks body = .ok as) : ∀ a ∈ as.toList, a.open_ = true := by
  intro a ha
  unfold ghAsks at h
  cases hp : Json.parse body with
  | error e => simp [hp, bind, Except.bind] at h
  | ok j =>
    simp only [hp, bind, Except.bind, pure, Except.pure, Except.ok.injEq] at h
    subst h
    simp only [Array.toList_filterMap, List.mem_filterMap] at ha
    obtain ⟨i, _, hi⟩ := ha
    exact subIssue_open i a hi

theorem mem_ghAsks (body : String) (j : Json) (arr : Array Json) (a : Ask) (hj : Json.parse body = .ok j) (har : j.getArr?.toOption = some arr) :
    a ∈ ((ghAsks body).toOption.getD #[]).toList ↔ ∃ i ∈ arr.toList, subIssue i = some a := by
  have har' : j.getArr? = .ok arr := by
    cases hg : j.getArr? <;> simp_all [Except.toOption]
  simp [ghAsks, hj, har', bind, Except.bind, pure, Except.pure, Except.toOption, List.mem_filterMap]

/-! ### Pages: `gh api --paginate` prints one JSON array per page

A charter of more than one page (30 sub-issues by default) arrives as several documents one after another. `ghAsks` reads one document, so it refused such an answer, and the chief could not list
its own charter (the old tick read every page, the agent did not). `pages` cuts the output into its documents; `ghPaged` reads each and joins the asks, in the order the pages came. -/

/-- The scan state: the characters still to read, the bracket depth, whether inside a string, whether the last character was a backslash, the current document (reversed) and the finished ones. -/
def pagesGo : List Char → Nat → Bool → Bool → List Char → List String → List String
  | [], _, _, _, cur, acc => if cur.any (fun c => !c.isWhitespace) then acc ++ [String.ofList cur.reverse] else acc
  | c :: cs, d, inS, esc, cur, acc =>
    if inS then
      if esc then pagesGo cs d true false (c :: cur) acc
      else if c == '\\' then pagesGo cs d true true (c :: cur) acc
      else if c == '"' then pagesGo cs d false false (c :: cur) acc
      else pagesGo cs d true false (c :: cur) acc
    else if c == '"' then pagesGo cs d true false (c :: cur) acc
    else if c == '[' || c == '{' then pagesGo cs (d + 1) false false (c :: cur) acc
    else if c == ']' || c == '}' then
      if d ≤ 1 then pagesGo cs 0 false false [] (acc ++ [String.ofList (c :: cur).reverse])
      else pagesGo cs (d - 1) false false (c :: cur) acc
    else if d == 0 && cur.isEmpty && c.isWhitespace then pagesGo cs 0 false false [] acc
    else pagesGo cs d false false (c :: cur) acc

/-- The JSON documents of paginated output: each top-level array or object is one (brackets inside strings do not count), and anything else left over is a document too (so it is refused when read). -/
def pages (body : String) : List String := pagesGo body.toList 0 false false [] []

/-- The open asks of a paginated answer: every page read as `ghAsks` reads one, joined in order. An answer with no document at all is refused, not read as an empty charter. -/
def ghPaged (body : String) : Except String (Array Ask) :=
  match pages body with
  | [] => .error "gh answered nothing"
  | ps => do pure ((← ps.mapM ghAsks).foldl (· ++ ·) #[])

/-- **One page is read as it always was.** -/
theorem ghPaged_one (body p : String) (h : pages body = [p]) : ghPaged body = ghAsks p := by
  simp [ghPaged, h, bind, Except.bind, pure, Except.pure, List.mapM_cons]
  cases ghAsks p <;> simp

theorem mapM_error_of_mem {α β : Type} (f : α → Except String β) (l : List α) (p : α) (hp : p ∈ l) (m : String) (h : f p = .error m) :
    ∃ m', l.mapM f = .error m' := by
  induction l with
  | nil => simp at hp
  | cons x xs ih =>
    rcases List.mem_cons.mp hp with rfl | hp
    · exact ⟨m, by simp [List.mapM_cons, h, bind, Except.bind]⟩
    · cases hx : f x with
      | error m1 => exact ⟨m1, by simp [List.mapM_cons, hx, bind, Except.bind]⟩
      | ok v =>
        obtain ⟨m2, h2⟩ := ih hp
        exact ⟨m2, by simp [List.mapM_cons, hx, bind, Except.bind, h2]⟩

theorem mapM_ok_mem {α β : Type} (f : α → Except String β) (l : List α) (rs : List β) (h : l.mapM f = .ok rs) :
    ∀ r ∈ rs, ∃ p ∈ l, f p = .ok r := by
  induction l generalizing rs with
  | nil => simp [List.mapM_nil, pure, Except.pure] at h; subst h; simp
  | cons x xs ih =>
    intro r hr
    cases hx : f x with
    | error m => simp [List.mapM_cons, hx, bind, Except.bind] at h
    | ok v =>
      cases hs : xs.mapM f with
      | error m => simp [List.mapM_cons, hx, hs, bind, Except.bind] at h
      | ok vs =>
        simp [List.mapM_cons, hx, hs, bind, Except.bind, pure, Except.pure] at h
        subst h
        rcases List.mem_cons.mp hr with rfl | hr
        · exact ⟨x, List.mem_cons_self .., hx⟩
        · obtain ⟨p, hp, hf⟩ := ih vs hs r hr
          exact ⟨p, List.mem_cons_of_mem _ hp, hf⟩

theorem foldl_append_mem (rs : List (Array Ask)) (acc : Array Ask) (a : Ask) (h : a ∈ (rs.foldl (· ++ ·) acc).toList) :
    a ∈ acc.toList ∨ ∃ r ∈ rs, a ∈ r.toList := by
  induction rs generalizing acc with
  | nil => exact Or.inl h
  | cons r rs ih =>
    rcases ih (acc ++ r) h with h1 | ⟨r', hr', ha⟩
    · simp only [Array.toList_append, List.mem_append] at h1
      rcases h1 with h1 | h1
      · exact Or.inl h1
      · exact Or.inr ⟨r, List.mem_cons_self .., h1⟩
    · exact Or.inr ⟨r', List.mem_cons_of_mem _ hr', ha⟩

/-- **A page that cannot be read refuses the whole answer** (an unread page is never skipped: the charter would be short). -/
theorem ghPaged_refuses (body : String) (p e : String) (hp : p ∈ pages body) (h : Json.parse p = .error e) : ∃ m, ghPaged body = .error m := by
  have hne : pages body ≠ [] := List.ne_nil_of_mem hp
  obtain ⟨m, hm⟩ := mapM_error_of_mem ghAsks (pages body) p hp e (ghAsks_refused p e h)
  refine ⟨m, ?_⟩
  unfold ghPaged
  split
  · rename_i h0; exact absurd h0 hne
  · simp [hm, bind, Except.bind]

/-- Every ask of a paginated answer is open. -/
theorem ghPaged_open (body : String) (as : Array Ask) (h : ghPaged body = .ok as) : ∀ a ∈ as.toList, a.open_ = true := by
  intro a ha
  unfold ghPaged at h
  split at h
  · simp at h
  · cases hm : (pages body).mapM ghAsks with
    | error m => simp [hm, bind, Except.bind] at h
    | ok rs =>
      simp [hm, bind, Except.bind, pure, Except.pure] at h
      subst h
      rcases foldl_append_mem rs #[] a ha with h1 | ⟨r, hr, har⟩
      · simp at h1
      · obtain ⟨q, _, hq⟩ := mapM_ok_mem ghAsks (pages body) rs hm r hr
        exact ghAsks_open q r hq a har

-- the cut, on the shapes `gh` prints: two pages, brackets and quotes inside a body, a page of objects, whitespace between, junk, nothing
#guard pages "[1,2][3]" == ["[1,2]", "[3]"]
#guard pages "[{\"a\":1}]\n[{\"b\":2}]\n" == ["[{\"a\":1}]", "[{\"b\":2}]"]
#guard pages "[{\"body\":\"x ] [ y \\\" ]\"}][2]" == ["[{\"body\":\"x ] [ y \\\" ]\"}]", "[2]"]
#guard pages "[[1],[2]]" == ["[[1],[2]]"]
#guard pages "  [1]  " == ["[1]"]
#guard pages "" == []
#guard pages "boom" == ["boom"]
#guard pages "]" == ["]"]
#guard pages "[1] boom" == ["[1]", "boom"]

/-- The asks the backend lists, from what the handler fetched: the directory's files, or `gh`'s answer. -/
def Target.asks : Target → List (String × String) → String → Except String (Array Ask)
  | .file _, files, _ => .ok (fileAsks files)
  | .gh .., _, body => ghPaged body

theorem asks_file (dir : String) (fs : List (String × String)) (b : String) : (Target.file dir).asks fs b = .ok (fileAsks fs) := rfl

theorem asks_gh (r : String) (c : Nat) (w : Bool) (fs : List (String × String)) (b : String) : (Target.gh r c w).asks fs b = ghPaged b := rfl

theorem reads_file (dir : String) : (Target.file dir).reads = { dir := some (dir ++ "/asks") } := rfl

theorem reads_gh (r : String) (c : Nat) (w : Bool) :
    (Target.gh r c w).reads = { gh := some ["api", s!"repos/{r}/issues/{c}/sub_issues", "--paginate"] } := rfl

/-! ### What a write is -/

/-- What a note or a decision request does in the world, in this order: make a directory, append to a file, write a file, run each `gh` call (each must succeed), say a line on stderr. -/
structure Effects where
  mkdir  : Option String := none
  append : Option (String × String) := none
  write  : Option (String × String) := none
  gh     : List (List String) := []
  warn   : Option String := none

/-- May this ledger call `gh` to write? Only a GitHub ledger with writes on. -/
def Target.posts : Target → Bool
  | .file _ => false
  | .gh _ _ w => w

def comment (repo : String) (issue : Nat) (body : String) : List String :=
  ["issue", "comment", toString issue, "--repo", repo, "--body", body]

/-- A status note against an ask: a line appended to the ask's log (offline), or a comment (GitHub, when writes are on). -/
def Target.note : Target → Nat → String → Effects
  | .file dir, issue, text => { mkdir := some (dir ++ "/out"), append := some (dir ++ s!"/out/{issue}.log", text ++ "\n") }
  | .gh repo _ write, issue, text =>
    if write then { gh := [comment repo issue text] }
    else { warn := some s!"[ledger] (writes off) would comment on #{issue}: {text.take 80}" }

/-- The text of a decision request: a heading the principal can answer without reading a thread. -/
def decisionText (key : Nat) (text : String) : String := s!"## Decision required (key {key})\n\n{text}"

/-- A decision request: a file of its own (offline), or a comment and then the `awaiting-user` label (GitHub, when writes are on). -/
def Target.decision : Target → Nat → Nat → String → Effects
  | .file dir, issue, key, text => { mkdir := some (dir ++ "/decisions"), write := some (dir ++ s!"/decisions/{issue}-{key}.md", decisionText key text ++ "\n") }
  | .gh repo _ write, issue, key, text =>
    if write then { gh := [comment repo issue (decisionText key text), ["issue", "edit", toString issue, "--repo", repo, "--add-label", "awaiting-user"]] }
    else { warn := some s!"[ledger] (writes off) would request decision {key} on #{issue}" }

theorem note_posts_need_writes (t : Target) (i : Nat) (s : String) (h : (t.note i s).gh ≠ []) : t.posts = true := by
  cases t with
  | file d => simp [Target.note] at h
  | gh r c w => cases w <;> simp_all [Target.note, Target.posts]

theorem decision_posts_need_writes (t : Target) (i k : Nat) (s : String) (h : (t.decision i k s).gh ≠ []) : t.posts = true := by
  cases t with
  | file d => simp [Target.decision] at h
  | gh r c w => cases w <;> simp_all [Target.decision, Target.posts]

/-- With writes off a note changes nothing in the world and says so. -/
theorem note_off_quiet (r : String) (c i : Nat) (s : String) :
    ((Target.gh r c false).note i s).gh = [] ∧ ((Target.gh r c false).note i s).append = none ∧ ((Target.gh r c false).note i s).write = none ∧
    ((Target.gh r c false).note i s).warn.isSome = true := by
  simp [Target.note]

theorem decision_off_quiet (r : String) (c i k : Nat) (s : String) :
    ((Target.gh r c false).decision i k s).gh = [] ∧ ((Target.gh r c false).decision i k s).append = none ∧ ((Target.gh r c false).decision i k s).write = none ∧
    ((Target.gh r c false).decision i k s).warn.isSome = true := by
  simp [Target.decision]

/-- With writes on, a note is one comment with its text, and a decision request is the comment of its heading, then the label. -/
theorem note_on (r : String) (c i : Nat) (s : String) : ((Target.gh r c true).note i s).gh = [comment r i s] := rfl

theorem decision_on (r : String) (c i k : Nat) (s : String) :
    ((Target.gh r c true).decision i k s).gh = [comment r i (decisionText k s), ["issue", "edit", toString i, "--repo", r, "--add-label", "awaiting-user"]] := rfl

theorem file_never_gh (d : String) (i k : Nat) (s : String) : ((Target.file d).note i s).gh = [] ∧ ((Target.file d).decision i k s).gh = [] := ⟨rfl, rfl⟩

theorem gh_never_files (r : String) (c : Nat) (w : Bool) (i k : Nat) (s : String) :
    ((Target.gh r c w).note i s).mkdir = none ∧ ((Target.gh r c w).note i s).append = none ∧ ((Target.gh r c w).note i s).write = none ∧
    ((Target.gh r c w).decision i k s).mkdir = none ∧ ((Target.gh r c w).decision i k s).append = none ∧ ((Target.gh r c w).decision i k s).write = none := by
  cases w <;> simp [Target.note, Target.decision]

/-- A `gh` call that exits non-zero fails the write with `gh`'s own words (the first word of the call, then its stderr trimmed). -/
def ghFailure (exitCode : UInt32) (args : List String) (stderr : String) : Option String :=
  if exitCode != 0 then some s!"gh {args.headD ""} failed: {stderr.trimAscii}" else none

/-- **A write `gh` refused is reported, not fatal**: the line on stderr that carries `gh`'s own words (the chief says it and carries on; the ledger is a reference, not the queue). -/
def ghFailureLine (msg : String) : String := s!"[ledger] {msg}; carrying on"

/-- **A refused write is said**: the line is exactly `gh`'s own words (its command and stderr), bracketed and followed by the words that it is not fatal. -/
theorem ghFailureLine_states (msg : String) : ghFailureLine msg = "[ledger] " ++ msg ++ "; carrying on" := rfl

theorem ghFailure_zero (a : List String) (e : String) : ghFailure 0 a e = none := by simp [ghFailure]

theorem ghFailure_some (c : UInt32) (a : List String) (e : String) (h : c ≠ 0) : (ghFailure c a e).isSome = true := by
  simp [ghFailure, h]

end LungSpec.Asks
