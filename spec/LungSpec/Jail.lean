/-! # The jail policy and its argv (glue inventory row 14)

The Python executor runs the model's code inside a bubblewrap jail. Which paths are mounted, in what order, read-only or writable, whether the
network is unshared and what the environment holds are DECISIONS, so they are made here, once, as a total function of a `Policy`. The driver
(`impl/Lung/Python.lean`) only renders the result into `bwrap`'s argument vector and runs it.

The argv is a list of `Op`s (one bubblewrap option with its operands each), rendered to strings by `render`. Statements are about the ops, not
the strings, so a path that happens to spell a flag (`--unshare-net`) is an operand and never an option. `argv` is byte-identical to the
pre-spec driver's: `impl/Lung/JailGolden.lean` pins it over 9720 configurations and three literal vectors.

Theorems (the order of mounts is what bubblewrap executes: a later mount shadows an earlier one):
* `network_unshared_unless_granted`, `network_granted_iff`: `--unshare-net` is present exactly when the policy does not grant the network;
* `host_readonly_first`: the first mount is the host, read-only, at `/`;
* `home_hidden`: when `$HOME` is a real directory it is covered by an empty tmpfs after the host is mounted, and every later mount lies at a path
  the policy named (nothing but the granted paths can bring a part of it back);
* `protect_after_workdir`, `protect_tail_readonly`: every protected path is mounted read-only AFTER the workdir bind, and nothing after the
  workdir bind is a writable mount, so no later mount can make a protected path writable again;
* `environment_cleared_first`: the environment is cleared before anything is set, and `$HOME` inside is `/tmp`, never the real home;
* `skill_target_inside`, `unsafe_name_refused`: a skill is mounted at `/tmp/skills/<name>` and ONLY when `<name>` is a safe single path component
  (`safeComponent`: non-empty, no `/`, no NUL, not `.` or `..`); a name that fails is dropped from the argv, so no skill mounts outside `/tmp/skills`
  (a name `../etc` used to mount at `/tmp/etc`, `.` over `/tmp/skills` itself, `a/b` inside another skill's tree). The name is repo-controlled text;
  the instructions spec (`LungSpec.Instructions.vet`) refuses it first, typed and visible in the system text, and this is the second wall;
* `oauth_hidden`, `oauth_absent`, `protect_after_workdir_no_oauth`: a login store named by the policy (`oauthDir`, the host's `oauth_dir`) that lies OUTSIDE the hidden home is covered by an empty tmpfs,
  the last mount of the jail, so no path under it is reachable by a jailed shell tool (the agent's core reads it outside); with no store named the argv is what it was, byte for byte;
* `git_protected_after_workdir`: the repository paths (the workdir's `.git`, and a linked worktree's repository) are read-only AFTER the workdir bind,
  so a hook or the config cannot be planted from inside: they run outside the jail. -/
namespace LungSpec.Jail

/-- Execution isolation mode for the jail:
* `bwrap`: full bubblewrap user-namespace sandbox (`argv` / `invocation`);
* `container`: container-level isolation (for container runtimes without unprivileged user namespaces, such as Azure Container Apps),
  running the guest directly in `workdir` with sanitized environment variables (`containerEnv`) instead of `bwrap`. -/
inductive JailMode where
  | bwrap
  | container
  deriving DecidableEq, Repr, Inhabited

/-- Parse a `JailMode` from a string (`"bwrap"` or `"container"`), failing closed on any other value. -/
def JailMode.ofString? : String → Option JailMode
  | "bwrap"     => some .bwrap
  | "container" => some .container
  | _           => none

/-- Canonical string label for a `JailMode`. -/
def JailMode.toString : JailMode → String
  | .bwrap     => "bwrap"
  | .container => "container"

/-- Everything the jail's shape depends on (the executor's `Config` without the timeout). Paths are strings. -/
structure Policy where
  store      : String
  workdir    : String
  skills     : List (String × String) := []   -- (skill name, real directory): read-only, mounted at `skillMount name` when the name is safe
  agentsSeen : String := ""
  workReadOnly : Bool := false
  protect    : List String := []              -- paths inside the workdir that must be read-only
  roExtra    : List String := []              -- extra read-only trees
  pathExtra  : String := ""
  network    : Bool := false
  /-- The host's login store (`oauth_dir`, `LUNG_OAUTH_DIR`): the agent's CORE reads it outside the jail, the shell tools inside must never. Empty = none named (the argv is then what it always was). -/
  oauthDir   : String := ""
  /-- Explicit isolation mode (`bwrap` | `container`). Defaults to `.bwrap`; `.container` runs without user namespaces. -/
  mode       : JailMode := .bwrap

/-- One bubblewrap option with its operands. -/
inductive Op where
  | dieWithParent | unsharePid | unshareIpc | unshareUts | unshareNet | clearenv
  | roBind (src dst : String) | bind (src dst : String)
  | dev (p : String) | proc (p : String) | tmpfs (p : String)
  | chdir (p : String) | setenv (k v : String)
  deriving DecidableEq, Repr

/-- The argument strings of one op (bubblewrap's own spelling). -/
def render : Op → List String
  | .dieWithParent => ["--die-with-parent"] | .unsharePid => ["--unshare-pid"] | .unshareIpc => ["--unshare-ipc"]
  | .unshareUts => ["--unshare-uts"] | .unshareNet => ["--unshare-net"] | .clearenv => ["--clearenv"]
  | .roBind s d => ["--ro-bind", s, d] | .bind s d => ["--bind", s, d]
  | .dev p => ["--dev", p] | .proc p => ["--proc", p] | .tmpfs p => ["--tmpfs", p]
  | .chdir p => ["--chdir", p] | .setenv k v => ["--setenv", k, v]

/-- A mount that makes its destination writable (an ro-bind does not; a tmpfs, a dev and a bind do). -/
def Op.writableMount : Op → Bool
  | .bind .. | .tmpfs _ | .dev _ => true
  | _ => false

/-- The destination an op mounts at, if it mounts. -/
def Op.dest : Op → Option String
  | .roBind _ d | .bind _ d => some d
  | .dev p | .proc p | .tmpfs p => some p
  | _ => none

/-- Namespaces, the host read-only, then the scratch `/dev`, `/proc`, `/tmp`. -/
def base : List Op :=
  [.dieWithParent, .unsharePid, .unshareIpc, .unshareUts, .clearenv, .roBind "/" "/", .dev "/dev", .proc "/proc", .tmpfs "/tmp"]

/-- Hide `$HOME` (credentials live there) unless it is unset or the root. -/
def homeOps (home : String) : List Op := if home.isEmpty || home == "/" then [] else [.tmpfs home]

/-- Where skills live in the jail. -/
def skillRoot : String := "/tmp/skills"

/-- A skill name that is one path component: non-empty, no `/`, no NUL, not `.` or `..`. Appended to `skillRoot` it names a CHILD of `skillRoot`
(and nothing else: `..` would climb out, `.` and the empty name would be `skillRoot` itself, a `/` would reach into another skill's tree). -/
def safeComponent (n : String) : Bool := !n.isEmpty && !n.contains '/' && !n.contains '\x00' && n != "." && n != ".."

/-- Where the skill called `n` is mounted. -/
def skillMount (n : String) : String := skillRoot ++ "/" ++ n

/-- The skills that may be mounted: those whose name is a safe component. The others are REFUSED, never rewritten. -/
def admittedSkills (p : Policy) : List (String × String) := p.skills.filter fun (n, _) => safeComponent n

/-- The skill mounts: read-only, at `skillMount` of an admitted name. -/
def skillOps (p : Policy) : List Op := (admittedSkills p).map fun (n, real) => .roBind real (skillMount n)

/-- The read-only grants: extra trees, then the skills at their jail mount points. -/
def grantOps (p : Policy) : List Op :=
  p.roExtra.map (fun r => .roBind r r) ++ skillOps p

/-- The workspace: the state dir writable, then the workdir (read-only for a validator) and the working directory. -/
def workBind (p : Policy) : Op := if p.workReadOnly then .roBind p.workdir p.workdir else .bind p.workdir p.workdir
def workOps (p : Policy) : List Op := [.bind p.store p.store, workBind p, .chdir p.workdir]

/-- After the workdir bind: the protected paths, read-only, then the network, then the environment. -/
def protectOps (p : Policy) : List Op := p.protect.map (fun r => .roBind r r)
def netOps (p : Policy) : List Op := if p.network then [] else [.unshareNet]
def pathValue (p : Policy) : String := "/usr/local/bin:/usr/bin:/bin" ++ (if p.pathExtra.isEmpty then "" else ":" ++ p.pathExtra)
def envOps (p : Policy) : List Op :=
  [.setenv "PATH" (pathValue p), .setenv "HOME" "/tmp", .setenv "LANG" "C.UTF-8", .setenv "PYTHONUNBUFFERED" "1",
   .setenv "LUNG_PY_STORE" p.store, .setenv "LUNG_AGENTS_SEEN" p.agentsSeen, .setenv "GIT_CONFIG_GLOBAL" "/dev/null",
   .setenv "GIT_OPTIONAL_LOCKS" "0", .setenv "GIT_TERMINAL_PROMPT" "0"]

/-- **The login store is hidden**: a directory named as the store (`oauth_dir`; not empty, not the root) is covered by an EMPTY tmpfs, the LAST mount of the jail (only `setenv`s follow): nothing mounted before it
(the host, a grant, the workdir, a protected path) and nothing after it can show a file of the store (`oauth_hidden`). The agent's core reads the store OUTSIDE the jail; the shell tools it starts run inside.
`home_hidden` already covers a store under `$HOME`; this covers one outside it. With no store named the segment is empty and the argv is what it always was. -/
def oauthOps (p : Policy) : List Op := if p.oauthDir.isEmpty || p.oauthDir == "/" then [] else [.tmpfs p.oauthDir]

/-- Everything after the workdir bind: the protected paths, the network, the login store's cover, then the environment. -/
def tailOps (p : Policy) : List Op := protectOps p ++ netOps p ++ oauthOps p ++ envOps p

def ops (p : Policy) (home : String) : List Op := base ++ homeOps home ++ grantOps p ++ workOps p ++ tailOps p

/-- The argument vector bubblewrap is run with (before `--` and the command). -/
def argv (p : Policy) (home : String) : List String := (ops p home).flatMap render

/-- The workdir's `.git` (a directory in a plain clone, the pointer file of a linked worktree). -/
def Policy.dotGit (p : Policy) : String := p.workdir ++ "/.git"

/-- The repository paths (the workdir's `.git`, and the repository a linked worktree points at) are PROTECTED paths: mounted read-only after the workdir
bind, so `git log` works and nothing can be planted (a hook or the config runs OUTSIDE the jail when the harness commits). They must not be granted
before the workdir bind: a later writable bind over the workdir re-exposes a `.git` inside it. (The driver then drops the paths that do not exist.) -/
def withGit (p : Policy) (common : Option String) : Policy := { p with protect := (p.protect ++ p.dotGit :: common.toList).eraseDups }

/-- The guest's interpreter, fixed. -/
def guestCmd : String := "/usr/bin/python3"

/-- The whole command line after `bwrap`: the jail, `--`, the guest interpreter and the guest script. -/
def invocation (p : Policy) (home script : String) : List String := argv p home ++ ["--", guestCmd, script]

/-- Whether the policy uses `bwrap` user-namespace sandboxing (false for `.container`). -/
def Policy.usesBwrap (p : Policy) : Bool := p.mode == .bwrap

/-- Sanitized environment pairs for `.container` mode (when user namespaces / `bwrap` are unavailable, e.g. Azure Container Apps):
the exact `setenv` pairs of `envOps p`, preserving `HOME=/tmp`, `GIT_CONFIG_GLOBAL=/dev/null`, and no host credentials. -/
def containerEnv (p : Policy) : List (String × String) :=
  (envOps p).filterMap fun
    | .setenv k v => some (k, v)
    | _ => none

/-- Planned command and argv for launching the guest under `p`:
* `.bwrap`: `("bwrap", invocation p home script)`
* `.container`: `(guestCmd, [script])` (no `bwrap`, no user namespaces). -/
def launchCmd (p : Policy) (home script : String) : String × List String :=
  match p.mode with
  | .bwrap     => ("bwrap", invocation p home script)
  | .container => (guestCmd, [script])

/-! ### The theorems -/

/-! Membership in each segment (the only facts the theorems need about them). -/

theorem mem_netOps {p : Policy} {o : Op} (h : o ∈ netOps p) : o = .unshareNet := by
  unfold netOps at h; split at h <;> simp_all

theorem mem_envOps {p : Policy} {o : Op} (h : o ∈ envOps p) : ∃ k v, o = .setenv k v := by
  simp only [envOps, List.mem_cons, List.mem_nil_iff, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> exact ⟨_, _, rfl⟩

theorem mem_protectOps {p : Policy} {o : Op} (h : o ∈ protectOps p) : ∃ r ∈ p.protect, o = .roBind r r := by
  simpa [protectOps, eq_comm] using h

theorem mem_grantOps {p : Policy} {o : Op} (h : o ∈ grantOps p) :
    (∃ r ∈ p.roExtra, o = .roBind r r) ∨ ∃ n real, (n, real) ∈ p.skills ∧ safeComponent n = true ∧ o = .roBind real (skillMount n) := by
  simp only [grantOps, skillOps, admittedSkills, List.mem_append, List.mem_map, List.mem_filter] at h
  rcases h with ⟨r, hr, rfl⟩ | ⟨⟨n, real⟩, ⟨hr, hn⟩, rfl⟩
  · exact .inl ⟨r, hr, rfl⟩
  · exact .inr ⟨n, real, hr, hn, rfl⟩

theorem workBind_cases (p : Policy) : workBind p = .roBind p.workdir p.workdir ∨ workBind p = .bind p.workdir p.workdir := by
  unfold workBind; split <;> simp

theorem mem_workOps {p : Policy} {o : Op} (h : o ∈ workOps p) :
    o = .bind p.store p.store ∨ o = workBind p ∨ o = .chdir p.workdir := by
  simpa [workOps] using h

/-! ### The theorems -/

/-- **The network is unshared unless granted.** -/
theorem network_unshared_unless_granted (p : Policy) (home : String) (h : p.network = false) : Op.unshareNet ∈ ops p home := by
  simp [ops, tailOps, netOps, h]

/-- Exactly: `--unshare-net` is present iff the policy does not grant the network (no other segment can produce it). -/
theorem network_granted_iff (p : Policy) (home : String) : Op.unshareNet ∈ ops p home ↔ p.network = false := by
  constructor
  · intro h
    simp only [ops, tailOps, List.mem_append] at h
    rcases h with (((h | h) | h) | h) | (((h | h) | h) | h)
    · simp [base] at h
    · unfold homeOps at h; split at h <;> simp_all
    · rcases mem_grantOps h with ⟨r, _, h⟩ | ⟨m, real, _, _, h⟩ <;> simp at h
    · rcases mem_workOps h with h | h | h
      · simp at h
      · rcases workBind_cases p with h' | h' <;> rw [h'] at h <;> simp at h
      · simp at h
    · rcases mem_protectOps h with ⟨r, _, h⟩; simp at h
    · unfold netOps at h; split at h <;> simp_all
    · unfold oauthOps at h; split at h <;> simp_all
    · rcases mem_envOps h with ⟨k, v, h⟩; simp at h
  · exact network_unshared_unless_granted p home

/-- **Every skill mount is a child of `/tmp/skills`**: each op of the skill segment is a read-only bind of a policy skill's directory at
`skillRoot ++ "/" ++ name`, and that name is a safe single path component (non-empty, no `/`, no NUL, not `.` or `..`). -/
theorem skill_target_inside (p : Policy) : ∀ o ∈ skillOps p,
    ∃ n real, (n, real) ∈ p.skills ∧ safeComponent n = true ∧ o = .roBind real (skillMount n) ∧ skillMount n = skillRoot ++ "/" ++ n := by
  intro o ho
  simp only [skillOps, admittedSkills, List.mem_map, List.mem_filter] at ho
  obtain ⟨⟨n, real⟩, ⟨hr, hn⟩, rfl⟩ := ho
  exact ⟨n, real, hr, hn, rfl, rfl⟩

private theorem skillMount_inj {a b : String} (h : skillMount a = skillMount b) : a = b := by
  simpa [skillMount] using h

/-- **A name that is not safe never reaches the argv**: no mount at the place such a name would name, in the skill segment, and none of the policy's ops
(the argv is the render of `ops`, `render_inj`) is a skill mount of a name that fails `safeComponent`. -/
theorem unsafe_name_refused (p : Policy) (n real : String) (h : safeComponent n = false) :
    Op.roBind real (skillMount n) ∉ skillOps p ∧ ∀ o ∈ skillOps p, o.dest ≠ some (skillMount n) := by
  refine ⟨fun hm => ?_, fun o ho hd => ?_⟩
  · obtain ⟨m, r, _, hs, he, _⟩ := skill_target_inside p _ hm
    have := skillMount_inj (Op.roBind.inj he).2
    subst this; simp_all
  · obtain ⟨m, r, _, hs, rfl, _⟩ := skill_target_inside p o ho
    have := skillMount_inj (Option.some.inj hd)
    subst this; simp_all

/-- **The first mount is the host, read-only, at `/`.** -/
theorem host_readonly_first (p : Policy) (home : String) :
    ((ops p home).filter (fun o => o.dest.isSome)).head? = some (.roBind "/" "/") := by
  simp [ops, base, Op.dest]

/-- **`$HOME` is hidden.** A real home directory (not unset, not `/`) is covered by an empty tmpfs after the host is mounted, and every
mount after that lies at a path the policy named: only a granted path can bring a part of the home back. -/
theorem home_hidden (p : Policy) (home : String) (h1 : home ≠ "") (h2 : home ≠ "/") :
    ∃ pre post, ops p home = pre ++ [.tmpfs home] ++ post ∧ Op.roBind "/" "/" ∈ pre ∧
      ∀ o ∈ post, ∀ d, o.dest = some d →
        d ∈ p.roExtra ++ p.skills.map (skillMount ∘ Prod.fst) ++ [p.store, p.workdir] ++ p.protect ++ [p.oauthDir] := by
  refine ⟨base, grantOps p ++ workOps p ++ tailOps p, ?_, by simp [base], ?_⟩
  · simp [ops, homeOps, h1, h2]
  · intro o ho d hd
    simp only [tailOps, List.mem_append] at ho
    rcases ho with (ho | ho) | (((ho | ho) | ho) | ho)
    · rcases mem_grantOps ho with ⟨r, hr, rfl⟩ | ⟨m, real, hr, _, rfl⟩
      · simp [Op.dest] at hd; subst hd; simp [hr]
      · simp [Op.dest] at hd; subst hd; exact List.mem_append.2 (.inl (List.mem_append.2 (.inl (List.mem_append.2 (.inl (List.mem_append.2 (.inr
          (List.mem_map.2 ⟨(m, real), hr, rfl⟩))))))))
    · rcases mem_workOps ho with rfl | rfl | rfl
      · simp [Op.dest] at hd; subst hd; simp
      · rcases workBind_cases p with h | h <;> rw [h] at hd <;> simp [Op.dest] at hd <;> subst hd <;> simp
      · simp [Op.dest] at hd
    · rcases mem_protectOps ho with ⟨r, hr, rfl⟩; simp [Op.dest] at hd; subst hd; simp [hr]
    · rw [mem_netOps ho] at hd; simp [Op.dest] at hd
    · unfold oauthOps at ho; split at ho
      · simp at ho
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at ho; subst ho; simp [Op.dest] at hd; subst hd; simp
    · rcases mem_envOps ho with ⟨k, v, rfl⟩; simp [Op.dest] at hd

/-- The cover of the login store is the only op of the tail that is not a read-only bind, a network flag or a `setenv`: if the tail has a writable mount, it is that empty tmpfs. -/
theorem mem_oauthOps {p : Policy} {o : Op} (h : o ∈ oauthOps p) : o = .tmpfs p.oauthDir := by
  unfold oauthOps at h; split at h <;> simp_all

/-- **`oauth_hidden`: no path under the login store is reachable.** When the policy names a store (not empty, not `/`), the jail's mount list is some mounts, then the EMPTY tmpfs over the store, then ops that mount
nothing (only `setenv`s): the tmpfs is the last mount, so whatever any earlier mount (the host, a grant, the workdir, a protected path) put at or under the store is covered by it, and nothing later brings a
file back. -/
theorem oauth_hidden (p : Policy) (home : String) (h1 : p.oauthDir ≠ "") (h2 : p.oauthDir ≠ "/") :
    ∃ pre post, ops p home = pre ++ [.tmpfs p.oauthDir] ++ post ∧ Op.roBind "/" "/" ∈ pre ∧ ∀ o ∈ post, o.dest = none := by
  refine ⟨base ++ homeOps home ++ grantOps p ++ workOps p ++ protectOps p ++ netOps p, envOps p, ?_, by simp [base], ?_⟩
  · simp [ops, tailOps, oauthOps, h1, h2]
  · intro o ho
    obtain ⟨k, v, rfl⟩ := mem_envOps ho
    rfl

/-- **The mounts of the jail that name a path at or under the store are, besides the policy's own named paths, only the cover**: with no store named the argv is exactly what it was (`oauth_absent`). -/
theorem oauth_absent (p : Policy) (home : String) (h : p.oauthDir = "") :
    ops p home = base ++ homeOps home ++ grantOps p ++ workOps p ++ (protectOps p ++ netOps p ++ envOps p) := by
  simp [ops, tailOps, oauthOps, h, List.append_assoc]

/-- **`oauth_hidden` can apply**: a policy that names the store `/o` has the cover as its last mount, and the argv spells it `--tmpfs /o`; the same policy with no store has no such mount. -/
theorem oauth_hidden_witness :
    ((Op.tmpfs "/o") ∈ ops { store := "/s", workdir := "/w", oauthDir := "/o" } "" ∧
      ((ops { store := "/s", workdir := "/w", oauthDir := "/o" } "").drop 13).head? = some (.tmpfs "/o") ∧
      render (.tmpfs "/o") = ["--tmpfs", "/o"]) ∧
    Op.tmpfs "/o" ∉ ops { store := "/s", workdir := "/w" } "" := by
  refine ⟨⟨by decide, by decide, rfl⟩, by decide⟩

/-- **Protected paths are read-only after the workdir bind (order matters), and nothing after it can make them writable.** Every protected
path is a read-only bind in the tail that follows the workdir bind, and no op in that tail is a writable mount, EXCEPT the empty tmpfs over the login store
(`oauthOps`; none when the policy names no store, `protect_after_workdir_no_oauth`): an empty cover holds no file, so it cannot make a protected file writable. -/
theorem protect_after_workdir (p : Policy) (home : String) :
    ∃ pre post, ops p home = pre ++ [workBind p, .chdir p.workdir] ++ post ∧
      (∀ q ∈ p.protect, Op.roBind q q ∈ post) ∧ (∀ o ∈ post, o.writableMount = false ∨ o ∈ oauthOps p) := by
  refine ⟨base ++ homeOps home ++ grantOps p ++ [.bind p.store p.store], tailOps p, ?_, ?_, ?_⟩
  · simp [ops, workOps]
  · intro q hq; simp [tailOps, protectOps, hq]
  · intro o ho
    simp only [tailOps, List.mem_append] at ho
    rcases ho with ((ho | ho) | ho) | ho
    · rcases mem_protectOps ho with ⟨r, _, rfl⟩; exact Or.inl rfl
    · rw [mem_netOps ho]; exact Or.inl rfl
    · exact Or.inr ho
    · rcases mem_envOps ho with ⟨k, v, rfl⟩; exact Or.inl rfl

/-- **Without a login store, the original statement**: no op after the workdir bind is a writable mount. -/
theorem protect_after_workdir_no_oauth (p : Policy) (home : String) (h : p.oauthDir = "") :
    ∃ pre post, ops p home = pre ++ [workBind p, .chdir p.workdir] ++ post ∧
      (∀ q ∈ p.protect, Op.roBind q q ∈ post) ∧ (∀ o ∈ post, o.writableMount = false) := by
  obtain ⟨pre, post, he, hp, hw⟩ := protect_after_workdir p home
  refine ⟨pre, post, he, hp, fun o ho => ?_⟩
  rcases hw o ho with h' | h'
  · exact h'
  · simp [oauthOps, h] at h'

/-- The workdir is mounted read-only exactly when the policy says so; the state dir is always a writable bind. -/
theorem workdir_mode (p : Policy) (home : String) :
    (p.workReadOnly = true → Op.roBind p.workdir p.workdir ∈ ops p home) ∧
    (p.workReadOnly = false → Op.bind p.workdir p.workdir ∈ ops p home) ∧ Op.bind p.store p.store ∈ ops p home := by
  refine ⟨fun h => ?_, fun h => ?_, ?_⟩
  · simp [ops, workOps, workBind, h]
  · simp [ops, workOps, workBind, h]
  · simp [ops, workOps]

/-- **The environment is cleared, then set.** Everything before the environment segment (which holds the clear) sets nothing; everything in it
is a `setenv`. -/
theorem environment_cleared_first (p : Policy) (home : String) :
    ∃ pre, ops p home = pre ++ envOps p ∧ Op.clearenv ∈ pre ∧ (∀ o ∈ pre, ∀ k v, o ≠ .setenv k v) ∧
      (∀ o ∈ envOps p, ∃ k v, o = .setenv k v) := by
  refine ⟨base ++ homeOps home ++ grantOps p ++ workOps p ++ protectOps p ++ netOps p ++ oauthOps p, ?_, by simp [base], ?_, ?_⟩
  · simp [ops, tailOps]
  · intro o ho k v hk
    subst hk
    simp only [List.mem_append] at ho
    rcases ho with ((((((h | h) | h) | h) | h) | h) | h)
    · simp [base] at h
    · unfold homeOps at h; split at h <;> simp_all
    · rcases mem_grantOps h with ⟨r, _, h⟩ | ⟨m, real, _, _, h⟩ <;> simp at h
    · rcases mem_workOps h with h | h | h
      · simp at h
      · rcases workBind_cases p with h' | h' <;> rw [h'] at h <;> simp at h
      · simp at h
    · rcases mem_protectOps h with ⟨r, _, h⟩; simp at h
    · have := mem_netOps h; simp at this
    · have := mem_oauthOps h; simp at this
  · exact fun o ho => mem_envOps ho

/-- **The real home never leaks through the environment**: whatever is set as `HOME` is `/tmp`. -/
theorem home_env_is_tmp (p : Policy) (home v : String) (h : Op.setenv "HOME" v ∈ ops p home) : v = "/tmp" := by
  rcases environment_cleared_first p home with ⟨pre, he, _, hpre, _⟩
  rw [he, List.mem_append] at h
  rcases h with h | h
  · exact absurd rfl (hpre _ h "HOME" v)
  · unfold envOps at h
    simp only [List.mem_cons, List.mem_nil_iff, or_false, Op.setenv.injEq] at h
    rcases h with h | h | h | h | h | h | h | h | h <;> simp_all

/-- **The argv is unambiguous**: the strings determine the ops (no two ops render alike), so a theorem about the ops is a theorem about
what `bwrap` is given, and a path that spells a flag is an operand, never an option. -/
theorem render_inj (a b : Op) (h : render a = render b) : a = b := by
  cases a <;> cases b <;> simp_all [render]

theorem argv_render (p : Policy) (home : String) : argv p home = (ops p home).flatMap render := rfl

/-- **The command is last and fixed**: after the jail's options come `--`, the guest interpreter and the guest script, and nothing in the policy
can change which program runs. -/
theorem invocation_command_last (p : Policy) (home script : String) :
    (invocation p home script).drop (argv p home).length = ["--", guestCmd, script] := by
  simp [invocation]

theorem path_default (p : Policy) (h : p.pathExtra = "") : pathValue p = "/usr/local/bin:/usr/bin:/bin" := by
  simp [pathValue, h]

theorem path_set (p : Policy) (home : String) : Op.setenv "PATH" (pathValue p) ∈ ops p home := by
  simp [ops, tailOps, envOps]

/-- **The repository paths are read-only AFTER the workdir bind (the `.git` hole).** The workdir's `.git` and the repository a worktree points at are
read-only binds in the tail that follows the workdir bind, and nothing in that tail is a writable mount: no later bind can re-expose a `.git`
inside the workdir. -/
theorem git_protected_after_workdir (p : Policy) (common : Option String) (home : String) :
    ∃ pre post, ops (withGit p common) home = pre ++ [workBind p, .chdir p.workdir] ++ post ∧
      Op.roBind p.dotGit p.dotGit ∈ post ∧ (∀ c, common = some c → Op.roBind c c ∈ post) ∧
        (∀ o ∈ post, o.writableMount = false ∨ o ∈ oauthOps p) := by
  obtain ⟨pre, post, he, hp, hw⟩ := protect_after_workdir (withGit p common) home
  exact ⟨pre, post, he, hp _ (by simp [withGit]), fun c hc => hp _ (by simp [withGit, hc]), hw⟩

/-- A repository path is never granted BEFORE the workdir bind: the grants before it are exactly the policy's own. -/
theorem withGit_grants (p : Policy) (common : Option String) : grantOps (withGit p common) = grantOps p := rfl

/-- **`JailMode.ofString?` roundtrips `JailMode.toString` and refuses unknown modes fail-closed.** -/
theorem jailMode_roundtrip (m : JailMode) : JailMode.ofString? (JailMode.toString m) = some m := by
  cases m <;> rfl

theorem jailMode_unknown_refused (s : String) (hb : s ≠ "bwrap") (hc : s ≠ "container") :
    JailMode.ofString? s = none := by
  unfold JailMode.ofString?
  split <;> simp_all

/-- **`usesBwrap` is `true` iff `p.mode = .bwrap`, and `false` for `.container`.** -/
theorem usesBwrap_iff (p : Policy) : p.usesBwrap = true ↔ p.mode = .bwrap := by
  simp [Policy.usesBwrap]

theorem container_no_bwrap (p : Policy) (home script : String) (h : p.mode = .container) :
    p.usesBwrap = false ∧ launchCmd p home script = (guestCmd, [script]) := by
  simp [Policy.usesBwrap, launchCmd, h]

theorem bwrap_launchCmd (p : Policy) (home script : String) (h : p.mode = .bwrap) :
    launchCmd p home script = ("bwrap", invocation p home script) := by
  simp [launchCmd, h]

/-- **`containerEnv` preserves every `setenv` pair from `envOps p`, including `HOME=/tmp` and `GIT_CONFIG_GLOBAL=/dev/null`.** -/
theorem containerEnv_mem_iff (p : Policy) (k v : String) :
    (k, v) ∈ containerEnv p ↔ Op.setenv k v ∈ envOps p := by
  simp [containerEnv, envOps]

theorem containerEnv_home_is_tmp (p : Policy) (v : String) (h : ("HOME", v) ∈ containerEnv p) :
    v = "/tmp" := by
  rw [containerEnv_mem_iff] at h
  simp only [envOps, List.mem_cons, List.not_mem_nil, or_false, Op.setenv.injEq] at h
  rcases h with h | h | h | h | h | h | h | h | h <;> simp_all

/-! ### Non-vacuity witnesses for `JailMode` -/

example : JailMode.ofString? "bwrap" = some .bwrap ∧
    JailMode.ofString? "container" = some .container ∧
    JailMode.ofString? "invalid" = none := by decide

example :
    let p : Policy := { store := "/s", workdir := "/w", mode := .container }
    p.usesBwrap = false ∧
    launchCmd p "/home/u" "/s/guest.py" = (guestCmd, ["/s/guest.py"]) ∧
    ("HOME", "/tmp") ∈ containerEnv p := by
  decide

example :
    let p : Policy := { store := "/s", workdir := "/w", mode := .bwrap }
    p.usesBwrap = true ∧
    (launchCmd p "/home/u" "/s/guest.py").1 = "bwrap" := by
  decide

end LungSpec.Jail
