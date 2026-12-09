/* tests/robustness/libc-alloc/fail.c: an LD_PRELOAD allocator for
libc-alloc.sh. While armed, it counts calls of malloc, calloc, realloc
and the aligned allocators, and fails the n-th with ENOMEM, recording
the call stack for the sweep to print if the process then aborts. */

#include <errno.h>
#include <execinfo.h>
#include <stddef.h>
#include <stdlib.h>

extern void *__libc_malloc(size_t);
extern void *__libc_calloc(size_t, size_t);
extern void *__libc_realloc(void *, size_t);
extern void *__libc_memalign(size_t, size_t);

static int armed;
static long count, fail_at;

void *failmalloc_stack[64];
int failmalloc_depth;

void failmalloc_arm(long n) {
  count = 0;
  fail_at = n;
  failmalloc_depth = 0;
  armed = 1;
}

/* Disarms; whether the armed calls reached the n-th allocation. */
int failmalloc_disarm(void) {
  armed = 0;
  return count >= fail_at;
}

/* backtrace() loads libgcc on its first call, which allocates. */
__attribute__((constructor)) static void warm(void) {
  void *b[2];
  backtrace(b, 2);
}

static int fail_now(void) {
  if (!armed || ++count != fail_at) return 0;
  armed = 0;
  failmalloc_depth = backtrace(failmalloc_stack, 64);
  armed = 1;
  errno = ENOMEM;
  return 1;
}

void *malloc(size_t n) { return fail_now() ? NULL : __libc_malloc(n); }
void *calloc(size_t a, size_t b) { return fail_now() ? NULL : __libc_calloc(a, b); }
void *realloc(void *p, size_t n) { return fail_now() ? NULL : __libc_realloc(p, n); }
void *memalign(size_t a, size_t n) { return fail_now() ? NULL : __libc_memalign(a, n); }
void *aligned_alloc(size_t a, size_t n) { return fail_now() ? NULL : __libc_memalign(a, n); }
int posix_memalign(void **r, size_t a, size_t n) {
  if (fail_now()) return ENOMEM;
  void *p = __libc_memalign(a, n);
  if (p == NULL) return ENOMEM;
  *r = p;
  return 0;
}
