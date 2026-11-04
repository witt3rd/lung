// Conformance test of substrate/journal.c against docs/trust-boundary.md "Journal substrate contract" and spec/LungSpec/Substrate.lean.
// Built by scripts/test_substrate.sh; the syscalls journal.c makes (open, write, fsync, ftruncate, close) are interposed
// with --wrap so each assumption is exercised under injected failure and the order of calls is observed.
#define _GNU_SOURCE
#include <lean/lean.h>
#include <errno.h>
#include <fcntl.h>
#include <signal.h>
#include <stdarg.h>
#include <stdio.h>
#include <sys/stat.h>
#include <sys/wait.h>
#include <unistd.h>

lean_obj_res lung_journal_append(b_lean_obj_arg, b_lean_obj_arg, lean_obj_arg);
lean_obj_res lung_journal_truncate(b_lean_obj_arg, uint64_t, lean_obj_arg);
lean_obj_res lung_sha256_hex(b_lean_obj_arg);
lean_obj_res lung_hmac_sha256_hex(b_lean_obj_arg, b_lean_obj_arg);
int __real_open(const char *, int, ...);
ssize_t __real_write(int, const void *, size_t);
int __real_fsync(int);
int __real_ftruncate(int, off_t);
int __real_close(int);

static int failures;
#define CHECK(c, ...) do { if (!(c)) { failures++; fprintf(stderr, "FAIL %s:%d: %s: ", __FILE__, __LINE__, #c); fprintf(stderr, __VA_ARGS__); fputc('\n', stderr); } } while (0)

// ---- fault plan and trace -------------------------------------------------------------------------------------------------------
static struct {
  int short_max;            // each write delivers at most this many bytes (0: no limit)
  int eintr_first;          // the first write call fails with EINTR
  int fail_write_call;      // 1-based write call that fails with EIO (0: none)
  int fail_fsync_call;      // 1-based fsync call that fails with EIO
  int fail_ftruncate;       // ftruncate fails with EIO
  int crash_in_write;       // _exit(9) after the first write delivered this many bytes (a power cut mid-line)
  int crash_at_fsync;       // _exit(9) on entering the first fsync (the line is written, not yet durable)
} plan;
static char trace[512]; static int tn;
static int writes, fsyncs, opens, closes, dirfd_open, last_kind[1024];   // last_kind[fd]: 'F' file, 'D' directory
static void ev(char c) { if (tn < (int)sizeof trace - 1) trace[tn++] = c; }
static void reset(void) { memset(&plan, 0, sizeof plan); tn = 0; memset(trace, 0, sizeof trace); writes = fsyncs = opens = closes = dirfd_open = 0; }

int __wrap_open(const char *p, int flags, ...) {
  mode_t m = 0;
  if (flags & O_CREAT) { va_list a; va_start(a, flags); m = va_arg(a, mode_t); va_end(a); }
  int fd = __real_open(p, flags, m);
  if (fd >= 0) { opens++; if (fd < 1024) last_kind[fd] = (flags & O_DIRECTORY) ? 'D' : 'F'; }
  return fd;
}
ssize_t __wrap_write(int fd, const void *b, size_t n) {
  writes++;
  if (plan.eintr_first && writes == 1) { errno = EINTR; return -1; }
  if (plan.fail_write_call == writes) { errno = EIO; return -1; }
  size_t k = n;
  if (plan.short_max && k > (size_t)plan.short_max) k = (size_t)plan.short_max;
  if (plan.crash_in_write) { __real_write(fd, b, (size_t)plan.crash_in_write < n ? (size_t)plan.crash_in_write : n); _exit(9); }
  ssize_t r = __real_write(fd, b, k);
  if (r > 0) ev('W');
  return r;
}
int __wrap_fsync(int fd) {
  fsyncs++;
  if (plan.crash_at_fsync) _exit(9);
  if (plan.fail_fsync_call == fsyncs) { errno = EIO; return -1; }
  int r = __real_fsync(fd);
  if (r == 0) ev(fd < 1024 && last_kind[fd] == 'D' ? 'd' : 's');   // 's': the file is durable; 'd': its directory entry is
  return r;
}
int __wrap_ftruncate(int fd, off_t len) {
  if (plan.fail_ftruncate) { errno = EIO; return -1; }
  return __real_ftruncate(fd, len);
}
int __wrap_close(int fd) { closes++; return __real_close(fd); }

// ---- helpers ----------------------------------------------------------------------------------------------------------------------
static char dir[256];
static shim_obj *S(const char *s) { return lean_mk_string(s); }
static int append(const char *path, const char *line, size_t n, char **msg) {   // returns 1 for ok; msg = error text (caller frees)
  char *nl = malloc(n + 2); memcpy(nl, line, n); nl[n] = '\n';       // the caller supplies the terminating newline (Jnl: `l ++ "\n"`)
  shim_obj *p = S(path), *l = shim_new(0, nl, n + 1); free(nl);
  shim_obj *r = lung_journal_append(p, l, NULL);
  int ok = !r->err;
  if (msg) *msg = ok ? NULL : strdup(r->s);
  free(r->s); free(r); free(p->s); free(p); free(l->s); free(l);
  return ok;
}
static int truncate_to(const char *path, uint64_t len, char **msg) {
  shim_obj *p = S(path); shim_obj *r = lung_journal_truncate(p, len, NULL);
  int ok = !r->err;
  if (msg) *msg = ok ? NULL : strdup(r->s);
  free(r->s); free(r); free(p->s); free(p);
  return ok;
}
static size_t slurp(const char *path, char *buf, size_t cap) {
  int fd = open(path, O_RDONLY); if (fd < 0) return (size_t)-1;
  ssize_t n = read(fd, buf, cap); close(fd); return n < 0 ? 0 : (size_t)n;
}
static void path_in(char *out, const char *name) { snprintf(out, 300, "%s/%s", dir, name); }
// The reader of spec/LungSpec/Substrate.lean (`readLines`): the number of whole lines, and the length of the prefix holding them.
static int whole_lines(const char *b, size_t n, size_t *keep) {
  int k = 0; size_t last = 0;
  for (size_t i = 0; i < n; i++) if (b[i] == '\n') { k++; last = i + 1; }
  if (keep) *keep = last;
  return k;
}
static int has_msg(char *m, const char *what) { int r = m && strstr(m, what); free(m); return r; }
static int last_pos(char c) { for (int i = tn - 1; i >= 0; i--) if (trace[i] == c) return i; return -1; }
static int first_pos(char c) { for (int i = 0; i < tn; i++) if (trace[i] == c) return i; return -1; }

// ---- the assumptions ----------------------------------------------------------------------------------------------------------------
static void a1_ack_means_written_and_synced(void) {          // A1 fsync-before-ack, A2 order, A5 permissions
  char p[300], buf[256]; path_in(p, "a1"); reset();
  CHECK(append(p, "hello", 5, NULL), "append to a new file");
  CHECK(slurp(p, buf, sizeof buf) == 6 && !memcmp(buf, "hello\n", 6), "the file holds exactly the line and a newline");
  struct stat st; CHECK(stat(p, &st) == 0 && (st.st_mode & 0777) == 0600, "owner-only permissions, got %o", st.st_mode & 0777);
  CHECK(first_pos('s') > last_pos('W'), "every write precedes the file fsync (trace %s)", trace);
  CHECK(first_pos('d') > first_pos('s'), "the directory fsync follows the file fsync (trace %s)", trace);
  CHECK(fsyncs == 2, "a created file costs two fsyncs (file, directory), got %d", fsyncs);
  CHECK(opens == closes, "no descriptor leaked (%d opens, %d closes)", opens, closes);
  reset();
  CHECK(append(p, "world", 5, NULL), "append to an existing file");
  CHECK(fsyncs == 1 && last_pos('d') < 0, "an existing file is fsynced once and its directory not (trace %s)", trace);
  CHECK(slurp(p, buf, sizeof buf) == 12 && !memcmp(buf, "hello\nworld\n", 12), "append is at the end, earlier records untouched");
}
static void a2_bytes_verbatim(void) {                         // the line is written as bytes: NUL, high bytes, no re-encoding
  char p[300], buf[64]; path_in(p, "a2"); reset();
  const char line[] = "a\0b\xc3\xa9\xff{\"k\":1}";
  CHECK(append(p, line, sizeof line - 1, NULL), "append");
  CHECK(slurp(p, buf, sizeof buf) == sizeof line && !memcmp(buf, line, sizeof line - 1) && buf[sizeof line - 1] == '\n', "bytes verbatim");
}
static void a3_partial_and_interrupted_writes(void) {         // short writes and EINTR are completed, not reported
  char p[300], buf[64]; path_in(p, "a3"); reset(); plan.short_max = 1;
  CHECK(append(p, "0123456789", 10, NULL), "append with 1-byte short writes");
  CHECK(slurp(p, buf, sizeof buf) == 11 && !memcmp(buf, "0123456789\n", 11), "the whole line arrived");
  CHECK(last_pos('W') < first_pos('s'), "all 11 short writes precede the fsync (trace %s)", trace);
  reset(); plan.eintr_first = 1; path_in(p, "a3b");
  CHECK(append(p, "x", 1, NULL), "EINTR is retried");
  CHECK(slurp(p, buf, sizeof buf) == 2 && !memcmp(buf, "x\n", 2), "exactly one copy after EINTR");
}
static void a4_errors_are_reported_and_clean(void) {          // an error is returned, never swallowed, nothing is acknowledged, no fd leaks
  char p[300], buf[64], *m;
  path_in(p, "a4w"); reset(); plan.fail_write_call = 1;
  CHECK(!append(p, "lost", 4, &m) && has_msg(m, "journal write"), "write failure reported as a journal write error");
  CHECK(opens == closes && fsyncs <= 1, "failed write closes its descriptor (opens %d closes %d)", opens, closes);
  path_in(p, "a4w2"); reset(); plan.short_max = 3; plan.fail_write_call = 2;   // a torn tail: 3 bytes landed, then the failure
  CHECK(!append(p, "tornline", 8, &m) && has_msg(m, "journal write"), "failure after a partial write reported");
  size_t n = slurp(p, buf, sizeof buf), keep;
  CHECK(n == 3 && !memcmp(buf, "tor", 3) && whole_lines(buf, n, &keep) == 0, "the file holds a prefix of the line, the reader sees no record");
  path_in(p, "a4f"); reset(); plan.fail_fsync_call = 1;
  CHECK(!append(p, "synced?", 7, &m) && has_msg(m, "journal fsync"), "fsync failure reported (the record is NOT acknowledged)");
  CHECK(opens == closes, "failed fsync closes its descriptor (opens %d closes %d)", opens, closes);
  n = slurp(p, buf, sizeof buf);
  CHECK(n == 8 && !memcmp(buf, "synced?\n", 8), "an unacknowledged record may be present whole: the caller must treat the error as fatal");
  path_in(p, "a4d"); reset(); plan.fail_fsync_call = 2;
  CHECK(!append(p, "x", 1, &m) && has_msg(m, "journal dir fsync"), "directory fsync failure reported");
  path_in(p, "no/such/dir/j"); reset();
  CHECK(!append(p, "x", 1, &m) && has_msg(m, "journal open"), "open failure reported");
  CHECK(!append("/dev/full", "x", 1, &m) && has_msg(m, "journal write"), "a full disk (/dev/full, real ENOSPC) is an error");
}
static void a5_crash_leaves_whole_records_or_a_torn_tail(void) {   // a power cut mid-line or before fsync: prefix of the line; repair cuts it
  char p[300], buf[128], *m; path_in(p, "a5"); reset();
  CHECK(append(p, "first", 5, NULL), "first record");
  struct { const char *name; int in_write; int at_fsync; } cases[] = { {"mid-write", 4, 0}, {"before fsync", 0, 1} };
  for (int i = 0; i < 2; i++) {
    pid_t c = fork();
    if (c == 0) { reset(); plan.crash_in_write = cases[i].in_write; plan.crash_at_fsync = cases[i].at_fsync; append(p, "second", 6, NULL); _exit(0); }
    int st; waitpid(c, &st, 0);
    CHECK(WIFEXITED(st) && WEXITSTATUS(st) == 9, "%s: the child crashed as injected", cases[i].name);
    size_t n = slurp(p, buf, sizeof buf), keep;
    int k = whole_lines(buf, n, &keep);
    CHECK(k == 1 || k == 2, "%s: the reader sees the old log or the old log plus the line, got %d records", cases[i].name, k);
    CHECK(!(k == 2 && !(n == 13 && !memcmp(buf, "first\nsecond\n", 13))), "%s: a record the reader accepts is whole", cases[i].name);
    reset();
    CHECK(truncate_to(p, keep, &m), "%s: repair truncates", cases[i].name);
    n = slurp(p, buf, sizeof buf);
    CHECK(n == keep && whole_lines(buf, n, NULL) == k, "%s: repair keeps exactly the whole records", cases[i].name);
    CHECK(fsyncs == 1 && last_pos('s') >= 0, "%s: truncate is fsynced", cases[i].name);
    reset(); truncate_to(p, 6, NULL);           // back to one record for the next case
  }
}
static void a6_truncate(void) {
  char p[300], buf[64], *m; path_in(p, "a6"); reset();
  append(p, "abc", 3, NULL); append(p, "def", 3, NULL); reset();
  CHECK(truncate_to(p, 4, NULL), "truncate");
  CHECK(slurp(p, buf, sizeof buf) == 4 && !memcmp(buf, "abc\n", 4), "cut to the length asked");
  CHECK(fsyncs == 1 && closes == opens, "fsynced, descriptor closed");
  reset(); plan.fail_ftruncate = 1;
  CHECK(!truncate_to(p, 1, &m) && has_msg(m, "journal truncate"), "ftruncate failure reported");
  CHECK(closes == opens, "descriptor closed on failure"); reset(); plan.fail_fsync_call = 1;
  CHECK(!truncate_to(p, 1, &m) && has_msg(m, "journal fsync"), "fsync failure after truncate reported");
  reset(); path_in(p, "absent");
  CHECK(!truncate_to(p, 0, &m) && has_msg(m, "journal open"), "a missing file is an error, not created");
}
static void a7_concurrent_appends_do_not_interleave(void) {   // O_APPEND: whole lines from concurrent writers stay whole (the flock fence is what keeps one writer)
  char p[300]; path_in(p, "a7"); reset();
  enum { KIDS = 4, EACH = 150, LEN = 3000 };
  for (int k = 0; k < KIDS; k++) if (fork() == 0) {
    char line[LEN]; memset(line, 'a' + k, LEN);
    for (int i = 0; i < EACH; i++) if (!append(p, line, LEN, NULL)) _exit(2);
    _exit(0);
  }
  for (int k = 0; k < KIDS; k++) { int st; wait(&st); CHECK(WIFEXITED(st) && WEXITSTATUS(st) == 0, "writer finished"); }
  FILE *f = fopen(p, "r"); static char l[LEN + 8]; int count = 0, bad = 0;
  while (f && fgets(l, sizeof l, f)) {
    size_t n = strlen(l);
    if (n != LEN + 1 || l[n - 1] != '\n') { bad++; continue; }
    for (int i = 1; i < LEN; i++) if (l[i] != l[0]) { bad++; break; }
    count++;
  }
  if (f) fclose(f);
  CHECK(count == KIDS * EACH && bad == 0, "%d whole lines expected %d, %d damaged", count, KIDS * EACH, bad);
}
static void a8_digests(void) {                                // SHA-256 and HMAC-SHA-256 known answers (FIPS 180-4, RFC 4231 cases 1 and 6)
  shim_obj *e = S(""), *abc = S("abc");
  shim_obj *r1 = lung_sha256_hex(e), *r2 = lung_sha256_hex(abc);
  CHECK(!strcmp(r1->s, "e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855"), "sha256 of empty");
  CHECK(!strcmp(r2->s, "ba7816bf8f01cfea414140de5dae2223b00361a396177a9cb410ff61f20015ad"), "sha256 of abc");
  char k1[21]; memset(k1, 0x0b, 20); k1[20] = 0;
  shim_obj *key1 = S(k1), *d1 = S("Hi There"), *h1 = lung_hmac_sha256_hex(key1, d1);
  CHECK(!strcmp(h1->s, "b0344c61d8db38535ca8afceaf0bf12b881dc200c9833da726e9376c2e32cff7"), "hmac RFC 4231 case 1");
  char k6[132]; memset(k6, 0xaa, 131); k6[131] = 0;       // longer than the 64-byte block: hashed first
  shim_obj *key6 = S(k6), *d6 = S("Test Using Larger Than Block-Size Key - Hash Key First"), *h6 = lung_hmac_sha256_hex(key6, d6);
  CHECK(!strcmp(h6->s, "60e431591ee0b67f0d8a26aacbf5b77f8e0bc6213728c5140546040f0ee37f54"), "hmac RFC 4231 case 6 (long key)");
  shim_obj *all[] = {e, abc, r1, r2, key1, d1, h1, key6, d6, h6};
  for (unsigned i = 0; i < sizeof all / sizeof *all; i++) { free(all[i]->s); free(all[i]); }
}

int main(void) {
  const char *td = getenv("TMPDIR"); snprintf(dir, sizeof dir, "%s/lung-substrate-XXXXXX", td && *td ? td : "/tmp");   // per-run mkdtemp under TMPDIR
  if (!mkdtemp(dir)) { perror("mkdtemp"); return 2; }
  a1_ack_means_written_and_synced();
  a2_bytes_verbatim();
  a3_partial_and_interrupted_writes();
  a4_errors_are_reported_and_clean();
  a5_crash_leaves_whole_records_or_a_torn_tail();
  a6_truncate();
  a7_concurrent_appends_do_not_interleave();
  a8_digests();
  char cmd[300]; snprintf(cmd, sizeof cmd, "rm -rf '%s'", dir); if (system(cmd)) {}
  if (failures) { fprintf(stderr, "substrate contract: %d FAILED\n", failures); return 1; }
  puts("substrate contract: ok");
  return 0;
}
