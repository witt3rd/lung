import LungSpec.ShellGlob
/-! # The shell-pattern matcher against bash itself

`LungSpec.ShellGlob.globMatch` is compared with what bash decides for `case "$subject" in $pattern) ...` (the pattern unquoted, exactly as the lines of `scripts/protected-jail.sh` are used), on every pair of a corpus of patterns and subjects: `*` and its relatives,
`?`, bracket expressions (negated, ranges, a leading `]`, an unclosed `[`), escapes (a trailing `\`), and the patterns the jail's protected-path lists use, against subjects with `/`, a leading `.` and the empty string. The comparison runs bash as a process in
the C locale. The suite shows it can fail: a matcher whose `*` does not match `/` and one that ignores `!` negation are each caught. Test code: not part of what `lung-agent` executes. -/
namespace Lung.ShellGlobCheck
open LungSpec.ShellGlob

def patterns : List String :=
  ["*", "**", "a*", "*a", "a*b", "*/x", ".*", "?", "??", "[ab]", "[!ab]", "[^ab]", "[a-c]", "[]a]", "[!]a]", "[a", "a[", "\\*", "\\?", "\\\\", "a\\", "*.pub", "*.signers",
   "scripts/*", "scripts/land-direct", "?x*", "[a-c]*", "*[0-9]", "x/*/y", "", "a", "ab", "[a-]", "[-a]", "*?*", "\\[a]"]

def subjects : List String :=
  ["", "a", "ab", "b", "x", "*", "?", "\\", "/", "a/b", ".a", "k.pub", "dir/k.signers", "scripts/land-direct", "scripts/x/y", "x/m/y", "ax", "z9", "[a", "]", "-", "[a]"]

/-- What bash decides for this pair. -/
def bashSays (pattern subject : String) : IO Bool := do
  let o ← IO.Process.output { cmd := "bash", args := #["-c", "case \"$1\" in $2) printf y;; *) printf n;; esac", "_", subject, pattern], env := #[("LC_ALL", some "C")] }
  if o.exitCode != 0 then throw (IO.userError s!"bash failed on {repr pattern} / {repr subject}: {o.stderr}")
  pure (o.stdout == "y")

/-- The pairs where the matcher disagrees with bash. -/
def disagreements (matcher : String → String → Bool) : IO (List String) := do
  let mut bad : List String := []
  for p in patterns do
    for s in subjects do
      let want ← bashSays p s
      if matcher p s != want then bad := bad ++ [s!"pattern {repr p} against {repr s}: bash says {want}"]
  pure bad

def honest (p s : String) : Bool := globMatch p.toList s.toList

def selfTest : IO UInt32 := do
  let mut bad := 0
  if patterns.length * subjects.length < 80 then IO.eprintln "[shell-glob] fewer than 80 pairs"; bad := bad + 1
  let ds ← disagreements honest
  unless ds.isEmpty do
    for d in ds.take 10 do IO.eprintln s!"[shell-glob] {d}"
    bad := bad + 1
  -- the suite can fail
  let noSlash (p s : String) : Bool := if s.contains '/' && p.contains '*' then false else honest p s
  if (← disagreements noSlash).isEmpty then IO.eprintln "[shell-glob] a matcher whose * does not match / passes (the suite cannot fail)"; bad := bad + 1
  let noNegation (p s : String) : Bool := honest (p.replace "[!" "[") s
  if (← disagreements noNegation).isEmpty then IO.eprintln "[shell-glob] a matcher that ignores ! negation passes (the suite cannot fail)"; bad := bad + 1
  pure (if bad == 0 then 0 else 1)

end Lung.ShellGlobCheck
