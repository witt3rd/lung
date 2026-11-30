import LeanJson.Compat
import LungSpec.PyStrike
/-! # One strike of the Python executor as the handler decided it before the spec did (`LungSpec.PyStrike`)

The theorems say only a strike over its limit kills the guest, a refused strike says why and the request carries the code. They do not say the words, the JSON and the paths are those
of `Python.Sandbox.strike`, `Reply.ofJson`, `Reply.render` and `gitCommonDir` before the spec decided. This suite writes the old code out as it stood (`old*`: the oracle) and compares the
spec's functions with it over the shapes a strike meets. Test code: not part of what `lung-agent` executes. -/
namespace Lung.PyStrikeCheck
open LeanJson.Compat LungSpec.PyStrike

/-- `Reply.ofJson` as it was. -/
def oldOfJson (j : Json) : Reply :=
  let s (k : String) := ((j.getObjVal? k).toOption.bind fun v => v.getStr?.toOption).getD ""
  { ok := ((j.getObjVal? "ok").toOption.bind fun v => v.getBool?.toOption).getD false,
    value := (j.getObjVal? "value").toOption.getD Json.null,
    stdout := s "stdout", stderr := s "stderr",
    error := (j.getObjVal? "error").toOption.bind fun v => v.getStr?.toOption }

/-- `Reply.render` as it was. -/
def oldRender (r : Reply) : String :=
  let parts : List String := [
    (if r.stdout.trimAscii.isEmpty then [] else [r.stdout.trimAscii.toString]),
    (match r.value with | .null => [] | .str v => [v] | v => [v.compress]),
    (if r.stderr.trimAscii.isEmpty then [] else [s!"[stderr]\n{r.stderr.trimAscii}"]),
    (match r.error with | some e => [s!"[error]\n{e.trimAscii}"] | none => [])].flatten
  if parts.isEmpty then "(no output)" else "\n".intercalate parts

/-- `gitCommonDir` as it was, over the text of the `.git` file. -/
def oldCommonDir (text : String) : Option String :=
  let line := (text.splitOn "\n").head!.trimAscii.toString
  if !line.startsWith "gitdir: " then none else
  let wtDir := System.FilePath.mk (line.drop 8).toString
  (wtDir.parent.bind (·.parent)).map (·.toString)

def sameReply (a b : Reply) : Bool :=
  a.ok == b.ok && a.value == b.value && a.stdout == b.stdout && a.stderr == b.stderr && a.error == b.error

def replies : List String :=
  ["{\"ok\":true,\"value\":42,\"stdout\":\"hi\\n\",\"stderr\":\"\"}", "{\"ok\":false,\"error\":\"boom\"}", "{}", "[]", "null", "{\"ok\":\"yes\",\"value\":\"str\",\"stdout\":5}",
   "{\"ok\":true,\"value\":null,\"stdout\":\"  \",\"stderr\":\" warn \\n\",\"error\":\"  trace  \"}", "{\"ok\":true,\"value\":{\"a\":[1,2]},\"error\":3}", "{\"value\":\"plain\"}",
   "{\"ok\":true,\"stdout\":\"a\\nb\",\"stderr\":\"e\",\"error\":\"x\",\"value\":\"v\"}"]

def gitFiles : List String :=
  ["gitdir: /r/.git/worktrees/x\n", "gitdir: /r/.git/worktrees/x", "  gitdir: /r/.git/worktrees/x  \n", "ref: refs/heads/main\n", "", "gitdir: x", "gitdir: /", "gitdir: ", "gitdir:/r/.git/worktrees/x",
   "gitdir: /a/b/c/d/.git/worktrees/w\nsecond line", "\ngitdir: /r/.git/worktrees/x", "gitdir: relative/.git/worktrees/x\n", "gitdir: /r/.git/worktrees/x/\n"]

def selfTest : IO UInt32 := do
  let mut bad := 0
  let chk (what : String) (c : Bool) : IO Nat := do
    unless c do IO.eprintln s!"[pystrike check] FAILED: {what}"
    pure (if c then 0 else 1)
  for t in replies do
    match Json.parse t with
    | .ok j =>
      bad := bad + (← chk s!"Reply.ofJson {repr t}" (sameReply (Reply.ofJson j) (oldOfJson j)))
      bad := bad + (← chk s!"render of {repr t}" ((Reply.ofJson j).render == oldRender (oldOfJson j)))
      -- the answer to that line, as the strike read it
      bad := bad + (← chk s!"answer {repr t}" (sameReply (answer t).reply (oldOfJson j) && (answer t).forget.isNone && (answer t).kill.isNone))
    | .error _ => pure ()
  bad := bad + (← chk "answer of an empty line is the guest's exit" ((answer "").reply.error == some "the guest exited; try again" && (answer "").forget.isSome && (answer "").kill.isNone && !(answer "").reply.ok))
  bad := bad + (← chk "answer of text that is not JSON" ((match Json.parse "oops{" with | .error e => (answer "oops{").reply.error == some s!"bad guest reply: {e}" | .ok _ => false) && (answer "oops{").forget.isNone))
  bad := bad + (← chk "no output" ((failed "").render == oldRender (failed "") && oldRender { ok := true, value := .null, stdout := "", stderr := "", error := none } == "(no output)"))
  bad := bad + (← chk "failed replies render as the old words" ((failed "x  ").render == "[error]\nx" && (failed "the guest died; try again").render == "[error]\nthe guest died; try again"))
  bad := bad + (← chk "the request line" (request 3 "print(1)\n" == (Json.mkObj [("id", toString 3), ("op", "strike"), ("code", "print(1)\n")]).compress ++ "\n"
    && request 0 "" == "{\"code\":\"\",\"id\":\"0\",\"op\":\"strike\"}\n"))
  bad := bad + (← chk "not written" (unsent.reply.error == some "the guest was not running; try again" && unsent.forget.isSome && unsent.kill.isNone && !unsent.reply.ok))
  bad := bad + (← chk "the guest died" (unread.reply.error == some "the guest died; try again" && unread.forget.isSome && unread.kill.isNone))
  bad := bad + (← chk "over the limit" ((late 3000).reply.error == some "the strike ran longer than 3s and was killed; your variables are kept, start the work again in smaller steps"
    && (late 3000).kill == some 3000 && (late 3000).forget.isSome && (late 120000).reply.error == some "the strike ran longer than 120s and was killed; your variables are kept, start the work again in smaller steps"
    && (late 999).reply.error == some "the strike ran longer than 0s and was killed; your variables are kept, start the work again in smaller steps"))
  for (t0, now, lim) in [(0, 0, 0), (5, 5, 10), (0, 10, 10), (0, 11, 10), (100, 99, 0), (7, 3000, 2999), (7, 3007, 3000), (7, 3008, 3000)] do
    bad := bad + (← chk s!"overdue {t0} {now} {lim}" (overdue t0 now lim == decide (now - t0 > lim)))
  for t in gitFiles do
    bad := bad + (← chk s!"commonDir {repr t}" (commonDir true false t == oldCommonDir t))
  bad := bad + (← chk "no .git, a plain clone" (commonDir false false "gitdir: /r/.git/worktrees/x" == none && commonDir true true "gitdir: /r/.git/worktrees/x" == none
    && commonDir true false "gitdir: /r/.git/worktrees/x\n" == some "/r/.git"))
  IO.println s!"pystrike check: {if bad == 0 then "all checks ok (the spec's request, reading, wording, verdicts, limit and worktree repository are the handler's old code's, byte for byte)" else s!"{bad} FAILED"}"
  return if bad == 0 then 0 else 1

end Lung.PyStrikeCheck
