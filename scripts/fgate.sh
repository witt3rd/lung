#!/usr/bin/env bash
# The footprint gate (Tier 1): what ONE more agent costs, as numbers (docs/measurements.md "Per-agent footprint"). Swarms are the goal, so this ratchet
# measures the per-agent footprint, never allocation-site counts (those stay a diagnostic in scripts/cgate.py).
#   scripts/fgate.sh                 measure, print every number, check the baseline and the budget; exit 1 on a rise or an over-budget number
#   scripts/fgate.sh --selftest      the same, then the negative self-tests (a fatter machine, a stale or missing baseline, tolerances) on the numbers just measured
#   scripts/fgate.sh --update        lower scripts/footprint-baseline.txt to the measurement (never raises it; refuses if anything rose; creates it if absent)
#   scripts/fgate.sh --report        measure and print the summary line only; exit 0 (for the PR body)
#   --baseline PATH                  read/write another baseline file
#   --no-build                       do not run `lake build` first (the binaries must be there)
#   --from FILE                      take the numbers from FILE (`key value` lines) instead of measuring (the self-tests)
# Measured (all deterministic: one thread, counting allocator `scripts/fgate-shim.c`, no clock):
#   m1  live bytes of one parked agent (commissioned, a model call in flight)                  impl/Lung/Footprint.lean, 20,000 distinct agents   tolerance 0%
#   m2  live bytes one tool turn adds to an agent's state                                      same probe, agents 10 turns old                    tolerance 0%
#   m3  allocations (and bytes) of one pure tool turn at depth 0 / 50 / 200 (the O(depth) term) same probe                                       tolerance 0%
#   m4  driver allocations of `lung-agent` (relinked with the shim, mock model, `recall` turns): per turn at depth 0 (c0), and the growth per unit of
#       depth (b): turn i costs c0 + b*i, solved from the runs of 0, 20 and 40 turns (init noise is +-5 allocations of 416,000)             tolerance 1%
#   m5  minor page faults of `lung-agent models` (min of 5 to 30; the startup cost)                                                             tolerance 1%
# Every number is measured in a pinned environment (env -i, fixed cwd, ASLR off, page cache normalised: see the m5 block): a gate whose measurement reads the ambient environment
# (LUNG_* knobs, environment size, how the binary file was made) is not deterministic, and the nested Tier 1 of the Tier 2 e2e step once measured m5 2001 against 1954-1960.
# m6 (idle PSS) and m7 (extra per tool-using agent) need a parked process and bwrap: scripts/fgate-slow.sh (Tier 2).
# BUDGET (the owner-adopted yardstick; the ceiling for a number AND for its baseline) is below; the baseline (scripts/footprint-baseline.txt) is the
# last measurement and may only fall: a number above baseline*(1+tolerance) fails, and a baseline above the budget fails.
set -euo pipefail
cd "$(dirname "$0")/.."
here=$(pwd)

# The gate cache (scripts/gate-cache.sh, docs/decisions/0014-gate-cache.md): Tier 1's default invocation (exactly `--selftest`: no other baseline, no --from, no --no-build) that PASSED on these very
# binaries, this kernel and these tools is not measured again; its stdout is replayed. Only a pass is stored (the key is taken after the run: the run builds), and a store that cannot write is not an error.
if [ "$*" = --selftest ] && [ -z "${FGATE_CACHE_CHILD:-}" ]; then
  scripts/gate-cache.sh lookup fgate && exit 0
  cout=$(mktemp); crc=0; FGATE_CACHE_CHILD=1 "$0" --selftest > "$cout" || crc=$?
  cat "$cout"; [ "$crc" != 0 ] || scripts/gate-cache.sh store fgate < "$cout"; rm -f "$cout"; exit "$crc"
fi

#       key                 budget  tolerance%
KEYS="  m1_bytes_per_agent  600     0
        m2_bytes_per_turn   140     0
        m3_allocs_d0        1300    0
        m3_allocs_d50       1300    0
        m3_allocs_d200      1300    0
        m3_bytes_d0         -       0
        m3_bytes_d50        -       0
        m3_bytes_d200       -       0
        m4_allocs_turn0     3600    1
        m4_alloc_slope      560     1
        m5_faults           2100    1"
mode=gate; base=scripts/footprint-baseline.txt; from=; build=1
while [ $# -gt 0 ]; do
  case $1 in
    --selftest) mode=selftest;; --update) mode=update;; --report) mode=report;;
    --baseline) base=$2; shift;;
    --from) from=$2; shift;;
    --no-build) build=0;;
    *) echo "usage: fgate.sh [--selftest|--update|--report] [--baseline PATH]" >&2; exit 2;;
  esac; shift
done
die() { echo "fgate: $*" >&2; exit 1; }

T=$(mktemp -d); srv=
cleanup() { [ -z "$srv" ] || kill "$srv" 2>/dev/null || true; rm -rf "$T"; }
trap cleanup EXIT

if [ -n "$from" ]; then cp "$from" "$T/m"; secs=0; else
# ---- measure -------------------------------------------------------------------------------------------------------------------------------------
t0=$(date +%s.%N)
[ "$build" = 0 ] || lake build lung-agent lung-footprint >/dev/null 2>"$T/build.err" || { cat "$T/build.err" >&2; die "build failed"; }
probe=.lake/build/bin/lung-footprint; agent=.lake/build/bin/lung-agent
[ -x "$probe" ] && [ -x "$agent" ] && [ -f .lake/build/scripts/fgate-shim.o ] || die "lung-agent, lung-footprint or the counting shim is not built"

# m1-m3: the pure machine
env -i PATH=/usr/bin:/bin LC_ALL=C "$probe" 2>/dev/null | grep -E '^(m[0-9]_[a-z0-9_]+) [0-9]+$' > "$T/m" || true
for k in m1_bytes_per_agent m2_bytes_per_turn m3_allocs_d0 m3_allocs_d50 m3_allocs_d200 m3_bytes_d0 m3_bytes_d50 m3_bytes_d200; do
  grep -q "^$k " "$T/m" || die "the probe printed no $k"
done

# m4: the driver, with the counting shim relinked into a scratch copy of lung-agent (test-only; never shipped)
wrap=-Wl,--wrap=lean_alloc_small_object_core,--wrap=mi_malloc,--wrap=mi_free
leanc -o "$T/agent-cnt" @"$agent.rsp" .lake/build/scripts/fgate-shim.o "$wrap" || die "could not relink lung-agent with the counting shim"
source scripts/mock-serve.sh
run_turns() {   # K -> allocation count of a run of K `recall` turns and a final reply (the mock model scripts it)
  local k=$1 rep='[' i
  for ((i = 0; i < k; i++)); do rep+='{"tool_calls":[{"name":"recall","arguments":{"handle":0}}]},'; done; rep+='"done"]'
  MOCK_LOG=/dev/null mock_serve "{\"replies\":$rep}"
  # hermetic (env -i): the agent reads dozens of LUNG_* knobs (profile, role, limits, orient, ...), so an ambient one is an input of the count; PATH, locale and HOME are pinned too
  # LUNG_ORIENT=0 LUNG_SKILLS=0: the agent stacks every AGENTS.md and lists every skill on the path from / down to its workdir ($T, under $TMPDIR) into its system text, and that text rides in every
  # request: with ~/AGENTS.md above a TMPDIR under $HOME the count was 42,847 + 485/depth, in /tmp 12,998 + 227/depth (measured on one binary, 2026-11-21). The filesystem is not an input of the count.
  timeout 60 env -i PATH=/usr/bin:/bin LC_ALL=C HOME="$T/hm.$k" FGATE_OUT="$T/cnt.$k" LUNG_HOME="$T/home.$k" LUNG_BASE_URL="http://127.0.0.1:$port/v1" LUNG_MODEL=mock LUNG_API_KEY=x \
    LUNG_ORIENT=0 LUNG_SKILLS=0 LUNG_CALLS_PER_HOUR=1000000 LUNG_JOURNAL="$T/j.$k" LUNG_WORKDIR="$T" LUNG_PY_STATE="$T/py.$k" "$T/agent-cnt" go > "$T/run.$k" 2>&1 || { cat "$T/run.$k" >&2; die "the counted lung-agent run ($k turns) failed"; }
  kill "$srv" 2>/dev/null || true; wait "$srv" 2>/dev/null || true; srv=
  grep -q "model calls $((k + 1))," "$T/run.$k" || die "the counted run of $k turns made the wrong number of model calls"
  sed -n 's/^allocs=\([0-9]*\) .*/\1/p' "$T/cnt.$k"
}
n0=$(run_turns 0); n20=$(run_turns 20); n40=$(run_turns 40)
[ -n "$n0" ] && [ -n "$n20" ] && [ -n "$n40" ] || die "no allocation counts from the counted lung-agent"
# turn i (0-based) costs c0 + b*i: A1 = n20-n0 = 20 c0 + 190 b, A2 = n40-n20 = 20 c0 + 590 b
awk -v a=$n0 -v b=$n20 -v c=$n40 'BEGIN { b1 = (c - b) - (b - a); s = b1 / 400; c0 = ((b - a) - 190 * s) / 20;
  printf "m4_allocs_turn0 %d\nm4_alloc_slope %d\n", c0 + 0.5, s + 0.5 }' >> "$T/m"

# m5: startup page faults of `lung-agent models` (the first model request is what the page tables pay for); min of 5
MOCK_LOG=/dev/null mock_serve '{"replies":["x"]}'
# The count is a function of the binary AND of ambient state, so the gate pins every input it can (a gate whose measurement reads the ambient environment is not a gate;
# main's Tier 2 e2e step once measured 2001 on the very binary Tier 1 measured 1954-1960 on, because the nested run used a COPY of it):
#   page cache  the binary is mapped from the page cache and the kernel maps up to 16 CACHED pages per fault, so the count depends on the folio layout the file's cache happens
#               to have: on how the file was made (linked, cp, reflink) and where. Seen (LOCAL and CI, same bytes): 1550, 1957 and 1999, even after dropping the file's cache and
#               reading it back, because readahead builds large folios for some files and not others. Pinned: the child runs from a memfd copy (tmpfs: one 4 kB folio per page, the
#               same layout for every file on every filesystem; the file in place, cache dropped and re-read, if memfd_create or exec from it is refused)
#   ASLR        the stack/mmap/heap alignment moved the count by +-10 between runs: the harness turns it off for the child (personality ADDR_NO_RANDOMIZE; kept if refused)
#   environment the child gets a fixed minimal one (env size moves the stack: 60 kB of environment added 30 faults; MIMALLOC_*/GLIBC_TUNABLES/LUNG_* change the allocator and the code)
#   orientation `lung-agent` stacks the AGENTS.md files and skills on the path above its workdir into the system text: LUNG_ORIENT=0 LUNG_SKILLS=0 in m4 and m5 (with ~/AGENTS.md above a TMPDIR under $HOME, m5 read 2152 for 1292)
#   cwd, argv   cwd is /; the count was verified the same for the binary at three different paths
#   huge pages  the allocator asks for MADV_HUGEPAGE on its 1 GB arena: a 2 MB page that cannot be allocated falls back to ~50-500 4 kB faults. A sample during which the
#               system's thp_fault_fallback counter moved is not counted (if every sample saw one, the minimum of all is used). With THP off for the process the count
#               is ~3000: THP is part of what is measured; the gate assumes the kernel setting is `always` or `madvise`.
# Not pinnable from here: the kernel's fault-around setting (64 kB by default), and a different glibc/ld.so (the baseline is the CI runner's). Verified LOCAL: the same count (+-1) for the
# binary made by the linker, cp, cp --reflink=never and cat, from three directories, with a 60 kB environment and LUNG_* set; the in-place fallback measures LOWER (large folios), never higher.
# The binary is linked -no-pie (lakefile.lean): a PIE pays ~690 copy-on-write faults for its relocated .data.rel.ro, which put the layout classes above 1992 (and 2.6 MB of private memory per agent).
# The count is then a floor plus small noise: take the minimum, and keep sampling (up to 30 runs) until it is inside what the gate allows; a real regression stays above it
# in every run and fails after 30
lim=2100
[ ! -f "$base" ] || lim=$(awk -v b="$(awk '$1 == "m5_faults" {print $2}' "$base")" 'BEGIN{ if (b == "") print 2100; else print int(b * 1.01) }')
python3 - "$agent" "$port" "$lim" >> "$T/m" <<'PY'
import ctypes, os, resource, subprocess, sys, tempfile
exe, port, lim = os.path.abspath(sys.argv[1]), sys.argv[2], int(sys.argv[3])
fd = os.open(exe, os.O_RDONLY); mem = None
try:
    mem = os.memfd_create("lung-agent")
    while (chunk := os.read(fd, 1 << 20)): os.write(mem, chunk)
    os.set_inheritable(mem, True); run_exe = f"/proc/self/fd/{mem}"
    subprocess.run(["lung-agent", "models"], env={}, cwd="/", capture_output=True, pass_fds=(mem,), executable=run_exe)     # raises OSError if the kernel refuses to exec it
except (AttributeError, OSError):
    mem = None; run_exe = exe; os.fsync(fd); os.posix_fadvise(fd, 0, 0, os.POSIX_FADV_DONTNEED); os.lseek(fd, 0, 0)
    while os.read(fd, 1 << 20): pass
os.close(fd)
libc = ctypes.CDLL(None, use_errno=True)
cur = libc.personality(0xffffffff)                 # query; ADDR_NO_RANDOMIZE (0x0040000) is inherited by every child, exec included
if cur != -1: libc.personality(cur | 0x0040000)
def fallbacks():
    try:
        for l in open("/proc/vmstat"):
            if l.startswith("thp_fault_fallback "): return int(l.split()[1])
    except OSError: pass
    return 0
best = clean = None
for i in range(30):
    if i >= 5 and (clean if clean is not None else best) <= lim: break
    env = {"PATH": "/usr/bin:/bin", "LC_ALL": "C", "HOME": "/nonexistent", "LUNG_HOME": tempfile.mkdtemp(), "LUNG_BASE_URL": f"http://127.0.0.1:{port}/v1", "LUNG_MODEL": "mock", "LUNG_API_KEY": "x", "LUNG_ORIENT": "0", "LUNG_SKILLS": "0"}
    f0 = fallbacks(); before = resource.getrusage(resource.RUSAGE_CHILDREN).ru_minflt
    r = subprocess.run(["lung-agent", "models"], env=env, capture_output=True, cwd="/", executable=run_exe, pass_fds=(mem,) if mem is not None else ())
    n = resource.getrusage(resource.RUSAGE_CHILDREN).ru_minflt - before
    if r.returncode != 0: sys.exit("lung-agent models failed")
    best = n if best is None else min(best, n)
    if fallbacks() == f0: clean = n if clean is None else min(clean, n)
print(f"m5_faults {clean if clean is not None else best}")
PY
kill "$srv" 2>/dev/null || true; wait "$srv" 2>/dev/null || true; srv=
secs=$(awk -v a="$t0" -v b="$(date +%s.%N)" 'BEGIN{printf "%.1f", b - a}')
fi

# ---- judge ---------------------------------------------------------------------------------------------------------------------------------------
val() { awk -v k="$2" '$1 == k {print $2}' "$1"; }
# evaluate MEASURED BASELINE: print one line per number; exit 1 if a number is over budget, above its baseline plus tolerance, or has no baseline
evaluate() {
  local meas=$1 bl=$2 bad=0 k budget tol m b
  while read -r k budget tol; do
    [ -n "$k" ] || continue
    m=$(val "$meas" "$k"); b=$(val "$bl" "$k")
    if [ -z "$m" ]; then echo "fgate: $k: not measured" >&2; bad=1; continue; fi
    if [ -z "$b" ]; then echo "fgate: $k: no baseline in $bl (create it with --update)" >&2; bad=1; continue; fi
    if [ "$budget" != - ] && [ "$m" -gt "$budget" ]; then echo "fgate: $k $m is over the budget $budget" >&2; bad=1; fi
    if [ "$budget" != - ] && [ "$b" -gt "$budget" ]; then echo "fgate: $k: the baseline $b is over the budget $budget (a baseline may only fall)" >&2; bad=1; fi
    if awk -v m="$m" -v b="$b" -v t="$tol" 'BEGIN{exit !(m > b * (1 + t / 100))}'; then
      echo "fgate: $k rose: $m > baseline $b (tolerance ${tol}%): the footprint of an agent may only fall" >&2; bad=1
    elif [ "$m" -lt "$b" ] && awk -v m="$m" -v b="$b" -v t="$tol" 'BEGIN{exit !(m < b * (1 - t / 100))}'; then
      echo "fgate: note: $k $m is below its baseline $b: run scripts/fgate.sh --update to keep the gain" >&2
    fi
  done <<<"$KEYS"
  return $bad
}
summary() { echo "footprint gate: m1 $(val "$1" m1_bytes_per_agent) B/agent, m2 $(val "$1" m2_bytes_per_turn) B/turn, m3 $(val "$1" m3_allocs_d0)/$(val "$1" m3_allocs_d50)/$(val "$1" m3_allocs_d200) allocs/turn at depth 0/50/200, m4 $(val "$1" m4_allocs_turn0)+$(val "$1" m4_alloc_slope)/depth allocs/turn, m5 $(val "$1" m5_faults) startup faults"; }

while read -r k v; do printf '%-20s %s\n' "$k" "$v"; done < "$T/m" | sed 's/^/footprint: /'
summary "$T/m"
echo "footprint: measured in ${secs}s (budget and baseline per number: scripts/fgate.sh header; baseline $base)"

case $mode in
report) exit 0;;
update)
  if [ ! -f "$base" ]; then
    : > "$T/none"; over=0
    while read -r k budget tol; do [ -n "$k" ] || continue; m=$(val "$T/m" "$k"); [ "$budget" = - ] || [ "$m" -le "$budget" ] || { echo "fgate: $k $m is over the budget $budget: not writing a baseline" >&2; over=1; }; done <<<"$KEYS"
    [ $over = 0 ] || exit 1
    cp "$T/none" "$T/new"
  else
    evaluate "$T/m" "$base" 2>/dev/null || die "a number rose (or is over budget): refusing to write; --update only lowers the baseline"
    cp "$base" "$T/new"
  fi
  { echo "# per-agent footprint (scripts/fgate.sh; impl/Lung/Footprint.lean, scripts/fgate-shim.c): the last measurement; every number may only FALL. Written only by 'scripts/fgate.sh --update', which never raises."
    while read -r k budget tol; do
      [ -n "$k" ] || continue; m=$(val "$T/m" "$k"); b=$(val "$T/new" "$k")
      if [ -z "$b" ] || [ "$m" -lt "$b" ]; then b=$m; fi
      echo "$k $b"
    done <<<"$KEYS"; } > "$T/out"
  if cmp -s "$T/out" "$base" 2>/dev/null; then echo "fgate: baseline unchanged"; else cp "$T/out" "$base"; echo "fgate: baseline written: $base"; fi
  exit 0;;
esac

[ -f "$base" ] || die "no baseline $base (create it with scripts/fgate.sh --update)"
evaluate "$T/m" "$base" || die "the footprint gate FAILED"
echo "footprint gate: ok"
[ "$mode" = selftest ] || exit 0

# ---- negative self-tests, on synthetic numbers built from the MEASURED ones (never from the committed baseline: a stale baseline must not make a
# ---- test pass for the wrong reason) -------------------------------------------------------------------------------------------------------------
st() { echo "footprint: selftest: $*"; }
expect_fail() { if evaluate "$2" "$3" >/dev/null 2>&1; then die "selftest: $1: the gate accepted it"; fi; }
expect_pass() { evaluate "$2" "$3" >/dev/null 2>&1 || die "selftest: $1: the gate rejected it"; }
bump() { awk -v k="$2" -v d="$3" '$1 == k {$2 = d == "x" ? int($2 * 1.5) : $2 + d} {print $1, $2}' "$1"; }   # bump FILE KEY DELTA (or x: times 1.5)
fixed=$T/fixed; cp "$T/m" "$fixed"      # the measurement as the baseline: must pass
expect_pass "the measurement against itself" "$T/m" "$fixed"
# a fatter machine: 200 more bytes of state per parked agent (and per turn) must fail, on the ratchet (0%) even where the budget has room
bump "$T/m" m1_bytes_per_agent 200 > "$T/fat1"; expect_fail "a machine 200 B fatter per agent" "$T/fat1" "$fixed"
bump "$T/m" m2_bytes_per_turn 1 > "$T/fat2"; expect_fail "one byte more per turn (tolerance 0%)" "$T/fat2" "$fixed"
for k in m3_allocs_d0 m3_allocs_d200 m3_bytes_d200; do bump "$T/m" "$k" 1 > "$T/fat3"; expect_fail "one more $k (tolerance 0%)" "$T/fat3" "$fixed"; done
# the budget is a ceiling even when the baseline was raised with it
awk '$1 == "m1_bytes_per_agent" {$2 = 601} {print $1, $2}' "$T/m" > "$T/over"; expect_fail "m1 over the budget 600, baseline raised to match" "$T/over" "$T/over"
# a baseline below the measurement (synthetic): fails
awk '$1 == "m1_bytes_per_agent" {$2 = $2 - 1} {print $1, $2}' "$T/m" > "$T/low"; expect_fail "a baseline one byte below the measured m1" "$T/m" "$T/low"
# the noisy numbers (m4, m5) have a stated tolerance of 1%: inside it passes, outside it fails
for k in m4_allocs_turn0 m4_alloc_slope m5_faults; do
  awk -v k="$k" '$1 == k {$2 = int($2 * 1.005)} {print $1, $2}' "$T/m" > "$T/fat"; expect_pass "$k +0.5% (inside its 1% tolerance)" "$T/fat" "$fixed"
  awk -v k="$k" '$1 == k {$2 = int($2 * 1.05) + 2} {print $1, $2}' "$T/m" > "$T/fat"; expect_fail "$k +5% (outside its 1% tolerance)" "$T/fat" "$fixed"
done
# a missing number or baseline line fails; so does a missing measurement
grep -v '^m5_faults' "$fixed" > "$T/nobase"; expect_fail "a baseline with no m5 line" "$T/m" "$T/nobase"
grep -v '^m4_alloc_slope' "$T/m" > "$T/nomeas"; expect_fail "a measurement with no m4 slope" "$T/nomeas" "$fixed"
# --update never raises: against a baseline that is 1 below the measurement it refuses and writes nothing; against one above it lowers
cp "$T/low" "$T/b1"; if scripts/fgate.sh --update --from "$T/m" --baseline "$T/b1" >/dev/null 2>&1 || ! cmp -s "$T/b1" "$T/low"; then die "selftest: --update raised or rewrote a baseline that the measurement exceeds"; fi
cp "$T/m" "$T/b2"; bump "$T/m" m1_bytes_per_agent 50 > "$T/hi"; scripts/fgate.sh --update --from "$T/m" --baseline "$T/b2" >/dev/null 2>&1; cmp -s "$T/b2" "$T/hi" && die "selftest: --update changed nothing"
{ echo "#"; bump "$T/m" m1_bytes_per_agent 50; } > "$T/b3"; scripts/fgate.sh --update --from "$T/m" --baseline "$T/b3" >/dev/null 2>&1 || die "selftest: --update failed on a baseline above the measurement"
[ "$(val "$T/b3" m1_bytes_per_agent)" = "$(val "$T/m" m1_bytes_per_agent)" ] || die "selftest: --update did not lower a baseline to the measurement"
st "ok (a fatter machine, a raised budget, a low baseline, tolerances, missing lines, --update refuses a rise)"
