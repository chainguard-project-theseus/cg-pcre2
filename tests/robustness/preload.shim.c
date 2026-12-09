/* tests/robustness/preload.shim.c: the LD_PRELOAD library of
tests/robustness/preload.c (run.sh builds it as a shared library and
preloads it). It interposes the allocator and two of libpcre2-8's
entry points, as a consumer's allocator or wrapper does, counts the
calls and forwards each to the next definition. */

#include <dlfcn.h>
#include <stddef.h>
#include <stdint.h>

#define PCRE2_CODE_UNIT_WIDTH 8
#include <pcre2.h>

extern void *__libc_malloc(size_t);
extern void *__libc_calloc(size_t, size_t);
extern void *__libc_realloc(void *, size_t);
extern void __libc_free(void *);

/* Counters the test reads through dlsym. */
long shim_mallocs, shim_frees, shim_compiles, shim_matches;

void *malloc(size_t n) {
  __atomic_add_fetch(&shim_mallocs, 1, __ATOMIC_RELAXED);
  return __libc_malloc(n);
}
void *calloc(size_t a, size_t b) {
  __atomic_add_fetch(&shim_mallocs, 1, __ATOMIC_RELAXED);
  return __libc_calloc(a, b);
}
void *realloc(void *p, size_t n) {
  __atomic_add_fetch(&shim_mallocs, 1, __ATOMIC_RELAXED);
  return __libc_realloc(p, n);
}
void free(void *p) {
  if (p != NULL) __atomic_add_fetch(&shim_frees, 1, __ATOMIC_RELAXED);
  __libc_free(p);
}

pcre2_code *pcre2_compile_8(PCRE2_SPTR p, PCRE2_SIZE l, uint32_t o, int *e, PCRE2_SIZE *off,
                            pcre2_compile_context *cc) {
  static pcre2_code *(*next)(PCRE2_SPTR, PCRE2_SIZE, uint32_t, int *, PCRE2_SIZE *,
                             pcre2_compile_context *);
  if (next == NULL) *(void **)&next = dlsym(RTLD_NEXT, "pcre2_compile_8");
  __atomic_add_fetch(&shim_compiles, 1, __ATOMIC_RELAXED);
  return next(p, l, o, e, off, cc);
}

int pcre2_match_8(const pcre2_code *c, PCRE2_SPTR s, PCRE2_SIZE l, PCRE2_SIZE st, uint32_t o,
                  pcre2_match_data *md, pcre2_match_context *mc) {
  static int (*next)(const pcre2_code *, PCRE2_SPTR, PCRE2_SIZE, PCRE2_SIZE, uint32_t,
                     pcre2_match_data *, pcre2_match_context *);
  if (next == NULL) *(void **)&next = dlsym(RTLD_NEXT, "pcre2_match_8");
  __atomic_add_fetch(&shim_matches, 1, __ATOMIC_RELAXED);
  return next(c, s, l, st, o, md, mc);
}
