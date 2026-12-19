/* Process boundary for lung-agent only. Let Lean's generated main finish its
 * task manager, return code and error reporting first. Returning to libc then
 * runs process-global destructors while libuv may still be closing signals.
 * Journal commits and resource cleanup belong in the driver, not at exit. */
#include <stdio.h>
#include <stdlib.h>

extern int __real_main(int, char **);
int __wrap_main(int argc, char **argv) {
  int code = __real_main(argc, argv);
  fflush(stdout);
  fflush(stderr);
  _Exit(code);
}
