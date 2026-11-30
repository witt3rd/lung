import LeanJson.Compat
import LungSpec.JsonRead
/-! # LungSpec.ServeWatch: the tick watchdog's numbers and its report

`lung-serve` ends a tick phase that has not ended in a deadline (165 ticks hung on roger from 15:25 to 16:20 UTC on 2026-11-17, 50 processes, 12 of them spinning, each started by the loop every 20 s;
docs/limits.md, "Tick watchdog"). The harm the number prevents is a hung process piling up; a tick takes under a second. This is the deadline (`LUNG_TICK_DEADLINE_S` overrides it for the test: the interpreter
reads that text, and a text that is not a whole number gives `none` here), how often the watchdog looks at the tick's done-flag (so that it stands down within `pollMs` of the tick's end: a process waits for its
dedicated threads when it exits), and the report script that records what the hung process was doing. Pure. Proved: `deadline_default`, `deadline_env` (with its witness), `steps_pos_iff` and `steps_witness`. -/
namespace LungSpec.ServeWatch

/-- The deadline of the tick phase, in seconds, when nothing overrides it. -/
def defaultSeconds : Nat := 120

/-- How often the watchdog looks at the done-flag, in milliseconds. -/
def pollMs : Nat := 200

/-- The deadline: the override (seconds) when there is one, else the default. -/
def deadline (override : Option Nat) : Nat := override.getD defaultSeconds

/-- The number of looks in a deadline. -/
def steps (seconds : Nat) : Nat := seconds * (1000 / pollMs)

theorem deadline_default : deadline none = 120 := rfl

theorem deadline_env (n : Nat) : deadline (some n) = n := rfl

theorem deadline_env_witness : deadline (some 2) = 2 := rfl

theorem steps_pos_iff (s : Nat) : 0 < steps s ↔ 0 < s := by
  unfold steps pollMs
  simp only [Nat.mul_pos_iff_of_pos_right (by decide : 0 < 1000 / 200)]

theorem steps_witness : steps 2 = 10 := rfl

/-- Structured hang event JSON line, built purely from UTC epoch ms, host id, PID and phase duration in seconds. -/
def hangJson (tMs : Nat) (host : String) (pid phaseS : Nat) : LeanJson.Compat.Json :=
  LeanJson.Compat.Json.mkObj
    [("ev", LeanJson.Compat.Json.str "hang"), ("t", (tMs : LeanJson.Compat.Json)),
     ("host", LeanJson.Compat.Json.str host), ("pid", (pid : LeanJson.Compat.Json)),
     ("phaseS", (phaseS : LeanJson.Compat.Json))]

def hangLine (tMs : Nat) (host : String) (pid phaseS : Nat) : String :=
  (hangJson tMs host pid phaseS).compress

theorem hangJson_ev (tMs : Nat) (host : String) (pid phaseS : Nat) :
    (hangJson tMs host pid phaseS).getObjVal? "ev" = .ok (LeanJson.Compat.Json.str "hang") :=
  LungSpec.Records.mkObj_get _ ["ev", "t", "host", "pid", "phaseS"] rfl (by decide) (by simp)

theorem hangJson_pid (tMs : Nat) (host : String) (pid phaseS : Nat) :
    (hangJson tMs host pid phaseS).getObjVal? "pid" = .ok (pid : LeanJson.Compat.Json) :=
  LungSpec.Records.mkObj_get _ ["ev", "t", "host", "pid", "phaseS"] rfl (by decide) (by simp)

theorem hangLine_witness :
    (hangJson 1700000000000 "h1" 4242 120).getObjVal? "ev" = .ok (LeanJson.Compat.Json.str "hang") ∧
    (hangJson 1700000000000 "h1" 4242 120).getObjVal? "pid" = .ok (4242 : LeanJson.Compat.Json) :=
  ⟨hangJson_ev _ _ _ _, hangJson_pid _ _ _ _⟩

/-- What a hung process was doing, as one shell script over `/proc` and `ps`: the threads and the kernel wait each is in, its children, its descriptors, the pressure and the load. A diagnostic: it decides nothing. -/
def report : String :=
  "echo \"== $(date -u +%FT%TZ) tick hang, pid $1\"; echo '== threads (tid state wchan %cpu age comm)'; ps -L -o tid,stat,wchan:32,pcpu,etimes,comm -p \"$1\"; echo '== children'; ps --ppid \"$1\" -o pid,stat,etimes,args; echo '== per-thread wait and syscall'; for t in /proc/$1/task/*; do echo \"$(cat $t/comm) wchan=$(cat $t/wchan) syscall=$(cut -c1-40 $t/syscall 2>/dev/null)\"; done; echo '== fds'; ls -l /proc/$1/fd; echo '== status'; grep -E 'State|VmRSS|VmSwap|Threads' /proc/$1/status; echo '== pressure and load'; cat /proc/pressure/cpu /proc/pressure/memory /proc/loadavg; free -m"

end LungSpec.ServeWatch
