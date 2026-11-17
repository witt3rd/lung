/-! # Affects: the lander's `affects` relation, as a proved pure function (decision 0048)

TODAY `scripts/lean-affects.sh` is the project's `LAND_AFFECTS_CMD` (vbm-land README "Reuse"; decision 0048): paths on stdin, the paths they affect on stdout. It decides in awk, which is deciding
glue (`docs/roadmap-to-vbm.md`): the import closure belongs in the spec. This module STATES that decision as pure functions. **Nothing calls it** (the spec lands first, as a module no `impl/`
imports); the boundary check that compares it with the REAL script over a fake tree is `Lung.AffectsCheck`.

What the script does, and where it lives here:

* `classify`: a Lean source under `spec/` or `impl/` (`Class.lean module`, the module being the path with `spec/` then `impl/` stripped, `.lean` stripped and `/` turned into `.`); a path of the
  global list (`lakefile.lean`, `lean-toolchain`, `lake-manifest.json`, `mise.toml`, `vendor/*`, `substrate/*`, `scripts/*`, `docs/trust-ledger.md`, `docs/proof-ledger.md`, `.land/*`,
  `AGENTS.md`) is `Class.global`; anything else is `Class.other`. The order of the script's `case` is kept: the Lean arm is tried first (so `spec/x.lean` is Lean, `scripts/x.lean` global).
  The module rule is the script's seed rule, byte for byte: it strips `spec/` and THEN `impl/` (so `spec/impl/A.lean` has the seed module `A`, while the awk half names that file `impl.A`).
  That inconsistency is the script's, ported not repaired; `edgeModule` is the awk half's rule (one strip), used by `edgeOf`.
* `importsOf`: the modules named by the `import` lines of a source text (a line that begins `import `, the rest split on blanks), a format WE define.
* `closure`: the files that import a seed module, transitively, with FUEL (structural recursion on a Nat; `es.length` rounds are enough, `closure_complete`): each round adds the files that import a
  seed or the module of a file already in. No well-founded recursion.
* `affects`: exactly what the script prints: for each input path in order `*` (global) or the path itself; then, when some input is a Lean source, the closure files (the script prints them in awk's
  hash order; as a SET and as a multiset they are what `affects` lists, the suite compares them sorted).

Proved (each with a concrete witness beside it): `closure_sound` (every file in the closure imports, directly or through modules that reach a seed, a seed), `closure_complete` (a file that imports a
seed or a closure module is in the closure, given fuel at least the number of edges), `affects_global` (a global path yields `*`), `classify_spec` (`spec/LungSpec/X.lean` is the module `LungSpec.X`;
`classify` is total because it is a function), `affects_eraseDups` (duplicate paths change nothing, as a set) and `affects_other` (a path outside `spec/`, `impl/` and the global list affects only
itself).

What is NOT proved here: that awk's `grep`-fed edges and `edgeOf` agree on files the suite does not try (a `\r` in a line, an `import` after a block comment), nor `lean`'s own header grammar. -/
namespace LungSpec.Affects

/-- What a path is to the lander: a Lean source (with its module), a path that affects everything, or a path that affects only itself. -/
inductive Class where
  /-- A Lean source under `spec/` or `impl/`, with its module name. -/
  | lean (module : String)
  /-- A path that builds or judges everything: the lander validates. -/
  | global
  /-- Any other path: it affects only itself. -/
  | other
  deriving Repr, DecidableEq

/-- An edge of the import graph: the file's path, its module, and the modules it imports. -/
abbrev Edge := String × String × List String

/-! ## Paths over characters -/

/-- Strip a prefix from a character list, when it is one. -/
def stripPre : List Char → List Char → Option (List Char)
  | [], l => some l
  | _ :: _, [] => none
  | p :: ps, c :: cs => if p = c then stripPre ps cs else none

/-- Strip a suffix from a character list, when it is one. -/
def stripSuf (s l : List Char) : Option (List Char) := (stripPre s.reverse l.reverse).map List.reverse

/-- `/` becomes `.`. -/
def slashDot (c : Char) : Char := if c = '/' then '.' else c

/-- The characters of `spec/`. -/
def specPre : List Char := "spec/".toList

/-- The characters of `impl/`. -/
def implPre : List Char := "impl/".toList

/-- The characters of `.lean`. -/
def leanSuf : List Char := ".lean".toList

/-- The script's first `case` arm over characters: `spec/*.lean` or `impl/*.lean`, and then its module `m=${p#spec/}; m=${m#impl/}; m=${m%.lean}; ${m//\//.}`. -/
def leanModuleChars (l : List Char) : Option (List Char) :=
  match stripPre specPre l, stripPre implPre l with
  | none, none => none
  | a, b =>
    let rest := (a.orElse fun _ => b).getD l
    match stripSuf leanSuf rest with
    | none => none
    | some _ =>
      let m1 := (stripPre specPre l).getD l
      let m2 := (stripPre implPre m1).getD m1
      (stripSuf leanSuf m2).map (fun m => m.map slashDot)

/-- The module of a Lean source path (`none` when the path is not one). -/
def leanModule (path : String) : Option String := (leanModuleChars path.toList).map String.ofList

/-- The paths of the global list that are matched exactly. -/
def globalExact : List String :=
  ["lakefile.lean", "lean-toolchain", "lake-manifest.json", "mise.toml", "docs/trust-ledger.md", "docs/proof-ledger.md", "AGENTS.md"]

/-- The global list's prefixes (`vendor/*`, `substrate/*`, `scripts/*`, `.land/*`). -/
def globalPrefix : List String := ["vendor/", "substrate/", "scripts/", ".land/"]

/-- Is the path one that builds or judges everything? -/
def isGlobal (path : String) : Bool :=
  globalExact.contains path || globalPrefix.any (fun p => (stripPre p.toList path.toList).isSome)

/-- **The script's `case`**: a Lean source first, then the global list, else the path stands alone. A total function. -/
def classify (path : String) : Class :=
  match leanModule path with
  | some m => .lean m
  | none => if isGlobal path then .global else .other

/-- The awk half's module rule for a file it found by `grep`: ONE strip of `spec/` or `impl/`, then `.lean`, `/` to `.`. -/
def edgeModule (path : String) : String :=
  let l := path.toList
  let m1 := (stripPre specPre l).getD ((stripPre implPre l).getD l)
  String.ofList (((stripSuf leanSuf m1).getD m1).map slashDot)

/-! ## The imports of a source text -/

/-- Split characters at newlines. -/
def splitLines (l : List Char) : List (List Char) :=
  let r := l.foldl (fun (st : List Char × List (List Char)) c =>
    if c = '\n' then ([], st.1.reverse :: st.2) else (c :: st.1, st.2)) ([], [])
  (r.1.reverse :: r.2).reverse

/-- Split characters at blanks (space, tab), dropping the empty pieces. -/
def splitBlanks (l : List Char) : List String :=
  let r := l.foldl (fun (st : List Char × List (List Char)) c =>
    if c = ' ' ∨ c = '\t' then ([], (if st.1 = [] then st.2 else st.1.reverse :: st.2)) else (c :: st.1, st.2)) ([], [])
  ((if r.1 = [] then r.2 else r.1.reverse :: r.2).reverse).map String.ofList

/-- The characters of `import `. -/
def importPre : List Char := "import ".toList

/-- The modules one line imports: the line begins `import ` and the rest is split on blanks; any other line imports nothing. -/
def lineImports (line : List Char) : List String :=
  match stripPre importPre line with
  | some rest => splitBlanks rest
  | none => []

/-- **The modules named by the `import` lines of a source text**, in order. -/
def importsOf (source : String) : List String := (splitLines source.toList).flatMap lineImports

/-- The edge of one file: its path, its module and the modules it imports. -/
def edgeOf (path source : String) : Edge := (path, edgeModule path, importsOf source)

/-! ## The closure, with fuel -/

/-- The modules known to reach a seed: the seeds and the modules of the files already in. -/
def mods (seeds : List String) (D : List Edge) : List String := seeds ++ D.map (fun e => e.2.1)

/-- Does the file import one of those modules? -/
def hit (seeds : List String) (D : List Edge) (e : Edge) : Bool := e.2.2.any (fun m => decide (m ∈ mods seeds D))

/-- One round: add the files that import a known module and are not in yet. -/
def step (es : List Edge) (seeds : List String) (D : List Edge) : List Edge :=
  D ++ es.filter (fun e => hit seeds D e && !decide (e ∈ D))

/-- `n` rounds, by structural recursion on the fuel. -/
def iter (es : List Edge) (seeds : List String) : Nat → List Edge → List Edge
  | 0, D => D
  | n + 1, D => iter es seeds n (step es seeds D)

/-- The closure's files after `fuel` rounds. -/
def closureFuel (fuel : Nat) (es : List Edge) (seeds : List String) : List String :=
  (iter es seeds fuel []).map (fun e => e.1)

/-- **The files that import a seed module, transitively**: `es.length` rounds are enough (`closure_complete`). -/
def closure (es : List Edge) (seeds : List String) : List String := closureFuel es.length es seeds

/-- What a path prints for itself: `*` when it is global, else itself. -/
def lineOf (path : String) : String := match classify path with | .global => "*" | _ => path

/-- The modules the Lean sources among the paths seed. -/
def seedsOf (paths : List String) : List String :=
  paths.filterMap (fun p => match classify p with | .lean m => some m | _ => none)

/-- **`affects`, with the closure as a parameter** (the suite's mutants swap it): each path's own line in order, then, when some path is a Lean source, the closure's files. -/
def affectsWith (cl : List Edge → List String → List String) (es : List Edge) (paths : List String) : List String :=
  paths.map lineOf ++ (if (seedsOf paths).isEmpty then [] else cl es (seedsOf paths))

/-- **What `scripts/lean-affects.sh` prints** (up to the order of the closure's files). -/
def affects (es : List Edge) (paths : List String) : List String := affectsWith closure es paths

/-! ## The closure is sound and complete -/

/-- A module reaches a seed: it is one, or it is the module of a file that imports a module that does. -/
inductive Reaches (es : List Edge) (seeds : List String) : String → Prop where
  /-- A seed reaches itself. -/
  | seed {m : String} : m ∈ seeds → Reaches es seeds m
  /-- A file of the graph that imports a reaching module: its own module reaches. -/
  | via {e : Edge} {i : String} : e ∈ es → i ∈ e.2.2 → Reaches es seeds i → Reaches es seeds e.2.1

/-- Every file in `D` is an edge that imports a reaching module. -/
def Inv (es : List Edge) (seeds : List String) (D : List Edge) : Prop :=
  ∀ e ∈ D, e ∈ es ∧ ∃ i ∈ e.2.2, Reaches es seeds i

theorem mods_reach {es : List Edge} {seeds : List String} {D : List Edge} (h : Inv es seeds D) {m : String}
    (hm : m ∈ mods seeds D) : Reaches es seeds m := by
  unfold mods at hm
  rcases List.mem_append.1 hm with hs | hd
  · exact Reaches.seed hs
  · obtain ⟨e, he, rfl⟩ := List.mem_map.1 hd
    obtain ⟨hes, i, hi, hr⟩ := h e he
    exact Reaches.via hes hi hr

theorem step_inv {es : List Edge} {seeds : List String} {D : List Edge} (h : Inv es seeds D) :
    Inv es seeds (step es seeds D) := by
  intro e he
  unfold step at he
  rcases List.mem_append.1 he with hd | hf
  · exact h e hd
  · obtain ⟨hes, hh⟩ := List.mem_filter.1 hf
    have hh' : hit seeds D e = true := (Bool.and_eq_true_iff.1 hh).1
    unfold hit at hh'
    obtain ⟨i, hi, hdi⟩ := List.any_eq_true.1 hh'
    exact ⟨hes, i, hi, mods_reach h (of_decide_eq_true hdi)⟩

theorem iter_inv {es : List Edge} {seeds : List String} (n : Nat) :
    ∀ D, Inv es seeds D → Inv es seeds (iter es seeds n D) := by
  induction n with
  | zero => intro D h; exact h
  | succ n ih => intro D h; exact ih _ (step_inv h)

/-- **Sound**: every file in the closure is an edge of the graph that imports a module that reaches a seed (a seed itself, or the module of a closure file that does). -/
theorem closure_sound (fuel : Nat) (es : List Edge) (seeds : List String) (p : String) (hp : p ∈ closureFuel fuel es seeds) :
    ∃ e ∈ es, e.1 = p ∧ ∃ i ∈ e.2.2, Reaches es seeds i := by
  unfold closureFuel at hp
  obtain ⟨e, he, rfl⟩ := List.mem_map.1 hp
  have hinv := iter_inv (es := es) (seeds := seeds) fuel [] (by intro e h; simp at h)
  obtain ⟨hes, hr⟩ := hinv e he
  exact ⟨e, hes, rfl, hr⟩

theorem step_sub (es : List Edge) (seeds : List String) (D : List Edge) : ∀ e, e ∈ D → e ∈ step es seeds D := by
  intro e he
  exact List.mem_append_left _ he

theorem iter_of_fix (es : List Edge) (seeds : List String) (D : List Edge) (h : step es seeds D = D) :
    ∀ n, iter es seeds n D = D := by
  intro n
  induction n with
  | zero => rfl
  | succ n ih => show iter es seeds n (step es seeds D) = D; rw [h]; exact ih

theorem iter_complete (es : List Edge) (seeds : List String) :
    ∀ (n : Nat) (D : List Edge), (es.filter (fun e => !decide (e ∈ D))).length ≤ n →
      ∀ e ∈ es, hit seeds (iter es seeds n D) e = true → e ∈ iter es seeds n D := by
  intro n
  induction n with
  | zero =>
    intro D hlen e he _
    have h0 : es.filter (fun e => !decide (e ∈ D)) = [] := List.eq_nil_of_length_eq_zero (by omega)
    refine Classical.byContradiction (fun hn => ?_)
    have : e ∈ es.filter (fun e => !decide (e ∈ D)) := List.mem_filter.2 ⟨he, by simpa using (show e ∉ D from hn)⟩
    rw [h0] at this
    simp at this
  | succ n ih =>
    intro D hlen e he hh
    by_cases hne : es.filter (fun e => hit seeds D e && !decide (e ∈ D)) = []
    · have hfix : step es seeds D = D := by unfold step; rw [hne]; simp
      have hit_it := iter_of_fix es seeds D hfix (n + 1)
      rw [hit_it] at hh ⊢
      refine Classical.byContradiction (fun hn => ?_)
      have : e ∈ es.filter (fun e => hit seeds D e && !decide (e ∈ D)) :=
        List.mem_filter.2 ⟨he, by simp [hh, hn]⟩
      rw [hne] at this
      simp at this
    · obtain ⟨e0, he0⟩ := List.exists_mem_of_ne_nil _ hne
      obtain ⟨he0es, he0p⟩ := List.mem_filter.1 he0
      have he0n : decide (e0 ∈ D) = false := by
        have := (Bool.and_eq_true_iff.1 he0p).2
        simpa using this
      have hlt : (es.filter (fun e => !decide (e ∈ step es seeds D))).length < (es.filter (fun e => !decide (e ∈ D))).length := by
        have hq : es.filter (fun e => !decide (e ∈ step es seeds D)) =
            (es.filter (fun e => !decide (e ∈ D))).filter (fun e => !decide (e ∈ step es seeds D)) := by
          rw [List.filter_filter]
          apply List.filter_congr
          intro x _
          by_cases hx : x ∈ D
          · have := step_sub es seeds D x hx
            simp [hx, this]
          · simp [hx]
        rw [hq]
        apply List.length_filter_lt_length_iff_exists.2
        refine ⟨e0, List.mem_filter.2 ⟨he0es, by simpa using he0n⟩, ?_⟩
        have : e0 ∈ step es seeds D := by
          unfold step
          exact List.mem_append_right _ he0
        simp [this]
      exact ih (step es seeds D) (by omega) e he hh

/-- **Complete**: given fuel at least the number of edges, a file that directly imports a seed or the module of a closure file is in the closure. -/
theorem closure_complete (fuel : Nat) (es : List Edge) (seeds : List String) (hf : es.length ≤ fuel)
    (e : Edge) (he : e ∈ es)
    (himp : ∃ i ∈ e.2.2, i ∈ seeds ∨ i ∈ (iter es seeds fuel []).map (fun x => x.2.1)) :
    e.1 ∈ closureFuel fuel es seeds := by
  unfold closureFuel
  have hh : hit seeds (iter es seeds fuel []) e = true := by
    obtain ⟨i, hi, hs⟩ := himp
    unfold hit
    apply List.any_eq_true.2
    refine ⟨i, hi, ?_⟩
    apply decide_eq_true
    unfold mods
    rcases hs with hs | hs
    · exact List.mem_append_left _ hs
    · exact List.mem_append_right _ hs
  have hmem := iter_complete es seeds fuel [] (Nat.le_trans (List.length_filter_le _ es) hf) e he hh
  exact List.mem_map.2 ⟨e, hmem, rfl⟩

/-- A concrete graph for the witnesses: `C` imports `B`, `B` imports `A`, `Z` imports only `Lean`. -/
def exEdges : List Edge :=
  [("spec/LungSpec/B.lean", "LungSpec.B", ["LungSpec.A"]), ("spec/LungSpec/C.lean", "LungSpec.C", ["LungSpec.B"]),
   ("spec/LungSpec/Z.lean", "LungSpec.Z", ["Lean"])]

/-- **The closure's hypothesis can hold**: seeded with `LungSpec.A`, the closure is `B` then `C` (through `B`), and not `Z`. -/
theorem closure_witness : closure exEdges ["LungSpec.A"] = ["spec/LungSpec/B.lean", "spec/LungSpec/C.lean"] := by decide

/-- **`closure_sound`'s witness**: `C` is in the closure and reaches the seed through `B`. -/
theorem closure_sound_witness : ∃ e ∈ exEdges, e.1 = "spec/LungSpec/C.lean" ∧ ∃ i ∈ e.2.2, Reaches exEdges ["LungSpec.A"] i := by
  refine closure_sound exEdges.length exEdges ["LungSpec.A"] "spec/LungSpec/C.lean" ?_
  show "spec/LungSpec/C.lean" ∈ closure exEdges ["LungSpec.A"]
  rw [closure_witness]; decide

/-- **`closure_complete`'s witness**: the hypotheses hold for `C` (fuel 3 = the edges) and it is in the closure. -/
theorem closure_complete_witness : "spec/LungSpec/C.lean" ∈ closureFuel exEdges.length exEdges ["LungSpec.A"] :=
  closure_complete exEdges.length exEdges ["LungSpec.A"] (Nat.le_refl _) ("spec/LungSpec/C.lean", "LungSpec.C", ["LungSpec.B"])
    (by decide) ⟨"LungSpec.B", by decide, Or.inr (by decide)⟩

/-! ## `affects` -/

/-- The empty seed list seeds nothing. -/
theorem closure_nil (es : List Edge) : closure es [] = [] := by
  have : ∀ n, iter es [] n [] = [] := by
    intro n
    apply iter_of_fix
    unfold step
    have : es.filter (fun e => hit [] [] e && !decide (e ∈ ([] : List Edge))) = [] := by
      apply List.filter_eq_nil_iff.2
      intro e _
      simp [hit, mods]
    rw [this]; rfl
  unfold closure closureFuel
  rw [this]; rfl

/-- `affects`, unfolded: the `if` is redundant, for no seed seeds nothing. -/
theorem affects_eq (es : List Edge) (paths : List String) : affects es paths = paths.map lineOf ++ closure es (seedsOf paths) := by
  unfold affects affectsWith
  by_cases h : (seedsOf paths).isEmpty = true
  · have : seedsOf paths = [] := List.isEmpty_iff.1 h
    rw [ite_eq_left h, this, closure_nil]
  · rw [ite_eq_right h]

theorem hit_congr {s1 s2 : List String} (h : ∀ m, m ∈ s1 ↔ m ∈ s2) (D : List Edge) (e : Edge) :
    hit s1 D e = hit s2 D e := by
  unfold hit mods
  have : ∀ m, (m ∈ s1 ++ D.map (fun e => e.2.1)) ↔ (m ∈ s2 ++ D.map (fun e => e.2.1)) := by
    intro m; simp only [List.mem_append, h m]
  simp only [this]

theorem iter_congr {s1 s2 : List String} (h : ∀ m, m ∈ s1 ↔ m ∈ s2) (es : List Edge) :
    ∀ (n : Nat) (D : List Edge), iter es s1 n D = iter es s2 n D := by
  intro n
  induction n with
  | zero => intro D; rfl
  | succ n ih =>
    intro D
    show iter es s1 n (step es s1 D) = iter es s2 n (step es s2 D)
    have : step es s1 D = step es s2 D := by
      unfold step
      have : es.filter (fun e => hit s1 D e && !decide (e ∈ D)) = es.filter (fun e => hit s2 D e && !decide (e ∈ D)) :=
        List.filter_congr (fun e _ => by rw [hit_congr h])
      rw [this]
    rw [this, ih]

/-- The closure depends on the seeds only as a set. -/
theorem closure_congr (es : List Edge) (s1 s2 : List String) (h : ∀ m, m ∈ s1 ↔ m ∈ s2) : closure es s1 = closure es s2 := by
  unfold closure closureFuel
  rw [iter_congr h]

/-- **A global path yields `*`.** -/
theorem affects_global (es : List Edge) (paths : List String) (p : String) (hp : p ∈ paths) (hg : classify p = .global) :
    "*" ∈ affects es paths := by
  rw [affects_eq]
  apply List.mem_append_left
  exact List.mem_map.2 ⟨p, hp, by simp [lineOf, hg]⟩

/-- **`affects_global`'s witness**: the hypotheses hold for `vendor/x/Y.lean` (a `.lean` file under `vendor/` is global, not a Lean source). -/
theorem affects_global_witness : classify "vendor/x/Y.lean" = .global ∧ "*" ∈ affects exEdges ["docs/a.md", "vendor/x/Y.lean"] := by
  refine ⟨by decide, affects_global _ _ "vendor/x/Y.lean" (by decide) (by decide)⟩

/-- **A path outside `spec/`, `impl/` and the global list affects only itself.** -/
theorem affects_other (es : List Edge) (p : String) (h : classify p = .other) : affects es [p] = [p] := by
  rw [affects_eq]
  have hs : seedsOf [p] = [] := by simp [seedsOf, h]
  rw [hs, closure_nil]
  simp [lineOf, h]

/-- **`affects_other`'s witness**: a document and a script under `pool/` stand alone. -/
theorem affects_other_witness :
    classify "docs/decisions/0001-direction.md" = .other ∧ affects exEdges ["docs/decisions/0001-direction.md"] = ["docs/decisions/0001-direction.md"] :=
  ⟨by decide, affects_other _ _ (by decide)⟩

theorem stripPre_append (p l : List Char) : stripPre p (p ++ l) = some l := by
  induction p with
  | nil => rfl
  | cons c cs ih => simp [stripPre, ih]

theorem stripSuf_append (s l : List Char) : stripSuf s (l ++ s) = some l := by
  unfold stripSuf
  rw [List.reverse_append, stripPre_append]
  simp

/-- **`spec/LungSpec/X.lean` is the module `LungSpec.X`** (for an `X` without a `/`): the module rule strips `spec/` and `.lean` and turns `/` into `.`. -/
theorem classify_spec (x : List Char) (hx : ∀ c ∈ x, c ≠ '/') :
    classify (String.ofList (specPre ++ ("LungSpec/".toList ++ x) ++ leanSuf)) = .lean (String.ofList ("LungSpec.".toList ++ x)) := by
  have hpath : specPre ++ ("LungSpec/".toList ++ x) ++ leanSuf = specPre ++ (("LungSpec/".toList ++ x) ++ leanSuf) := by simp
  have himpl : stripPre implPre (("LungSpec/".toList ++ x) ++ leanSuf) = none := by
    rfl
  have hmap : x.map slashDot = x := by
    conv => rhs; rw [← List.map_id x]
    apply List.map_congr_left
    intro c hc
    simp [slashDot, hx c hc]
  have hspec : stripPre implPre (specPre ++ (("LungSpec/".toList ++ x) ++ leanSuf)) = none := rfl
  unfold classify leanModule leanModuleChars
  rw [String.toList_ofList, hpath, stripPre_append, hspec]
  simp only [himpl, stripSuf_append, Option.getD_some, Option.getD_none, Option.orElse_some]
  have hl : List.map slashDot "LungSpec/".toList = "LungSpec.".toList := by decide
  simp only [Option.map_some, List.map_append, hl, hmap]

/-- **`classify_spec`'s witness**: the module of `spec/LungSpec/WorkEnv.lean`, decided; and a path of the global list and a doc, so the function is not constant. -/
theorem classify_witness :
    classify "spec/LungSpec/WorkEnv.lean" = .lean "LungSpec.WorkEnv" ∧ classify "impl/Lung/Check.lean" = .lean "Lung.Check" ∧
    classify "scripts/tier1.sh" = .global ∧ classify "docs/a.md" = .other := by decide

/-- A set is not changed by repeating a path: `affects` of the de-duplicated list has the same members. -/
theorem affects_eraseDups (es : List Edge) (paths : List String) (x : String) :
    x ∈ affects es paths.eraseDups ↔ x ∈ affects es paths := by
  have hseed : ∀ m, m ∈ seedsOf paths.eraseDups ↔ m ∈ seedsOf paths := by
    intro m
    unfold seedsOf
    simp only [List.mem_filterMap, List.mem_eraseDups]
  have hcl : closure es (seedsOf paths.eraseDups) = closure es (seedsOf paths) :=
    closure_congr es _ _ hseed
  rw [affects_eq, affects_eq, hcl]
  simp only [List.mem_append, List.mem_map, List.mem_eraseDups]

/-- **`affects_eraseDups`'s witness**: a list with a repeated Lean source, and the two sides agree on a member. -/
theorem affects_eraseDups_witness :
    "spec/LungSpec/C.lean" ∈ affects exEdges ["spec/LungSpec/A.lean", "spec/LungSpec/A.lean"].eraseDups := by
  rw [affects_eraseDups]; decide

end LungSpec.Affects
