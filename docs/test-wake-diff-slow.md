# Why scripts/test_wake_diff.sh takes ~70 s (other test scripts: under 17 s)

FACTS (measured on this box, binary present; instrumented copy of the same script, `--cases 60 --mutants`; the script was NOT edited):

1. Its own checks finish 18.6 s after start; the process exits at 68.5 s wall. So ~18.6 s is work and ~50 s is a stall after `sys.exit()` (scripts/wake_diff.py:221).
2. scripts/test_wake_diff.sh:12 runs exactly one thing, `python3 scripts/wake_diff.py`. No `sleep` of its own, no lake/lean build, no network, no model: every wait is a process start.
3. Per case, wake_diff.py:127 runs `bash scripts/chief-run` (measured 0.06 s) and wake_diff.py:131 runs `lung-agent wake` (0.03 s). chief-run itself forks ~5 `python3` heredocs (chief-run:50,76,129,140,156) plus `lung-agent ls`/`wake` (chief-run:33,57) — ~8 spawns per case.
4. Corpus is swept three times: base (wake_diff.py:196) 5.1 s, each of the two mutants re-sweeping all 63 cases (wake_diff.py:217-218) 4.8 s each = 14.7 s.
5. The 12 gate scenarios (wake_diff.py:139-152, run :203-204) cost 3.9 s: 5 of them hold a lock and pay `time.sleep(0.5)` (wake_diff.py:171) and ~0.55 s of teardown each; the other 7 cost ~0.08 s each.
6. The 3 KNOWN cases (wake_diff.py:198) plus corpus construction (`write_journal` :15-22, the 15 BODIES parses) cost ~0.2 s: negligible.
7. No timeout fires: `timeout=120` (:127,:131,:173,:174) and chief-run's `CHIEF_RUN_TIMEOUT=1800` (chief-run:155) are upper bounds only — the stub agent (:189) exits 0 at once.
8. THE SINGLE BIGGEST COST, ~50 s of the 68.5: the lock holders `Popen(["flock","-n",lock,"sleep","60"])` (wake_diff.py:168-169, 5 of them, gates 1,3,8,10,11). `terminate()`+`wait()` (:177) reaps the `flock` shell, not its `sleep 60` grandchild; the grandchild inherits the test's stdout/stderr — which test_wake_diff.sh:12 makes a pipe (`out=$(...)`) — so it holds the pipe open and the reader blocks until the last sleep ends (measured: stdout to a pipe 68.4 s, to a file 18.6 s, same run).
9. Secondary: the two mutant sweeps re-run all 63 cases to find the ~9-10 that differ, though only cases carrying a cap can distinguish the drift (mutant rewrite at wake_diff.py:213).

TWO LINES TO GET UNDER 10 s, every case kept: (1) hold the two locks in-process with `fcntl.flock` on an open fd closed in the `finally` (or start the holders with `start_new_session=True` and `os.killpg`), which removes the ~50 s exit stall; (2) parallelize `sweep()` over the per-case scratch dirs (:80-107 already isolates each case) with a small thread pool, turning the remaining ~18 s into ~3 s.
