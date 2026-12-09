/* tests/robustness/preload.c: LD_PRELOAD interposition (gate 12;
tests/robustness/README.md). run.sh preloads preload.shim.c's library,
which replaces malloc, calloc, realloc and free, pcre2_compile_8 and
pcre2_match_8 with counting wrappers.

The library must load and answer under the interposed allocator and
call it (cg-pcre2's own memory comes from libc's malloc, ABI-006), and
the caller's calls must reach the wrappers. Whether the library's own
inner calls (pcre2_substitute's match) go through the interposed
pcre2_match_8 goes to stderr, and must be its library's: libpcre2 calls
it through the PLT, and cg-pcre2 calls its matcher directly (ABI-046). */

#include "robust.h"

#include <dlfcn.h>
#include <stdlib.h>

static long *counter(const char *name) {
  long *c = dlsym(RTLD_DEFAULT, name);
  if (c == NULL) {
    printf("FAIL %s: the preload library is not loaded\n", name);
    exit(1);
  }
  return c;
}

int main(void) {
  say_library();
  setvbuf(stdout, NULL, _IOLBF, 0);
  long *mallocs = counter("shim_mallocs"), *frees = counter("shim_frees");
  long *compiles = counter("shim_compiles"), *matches = counter("shim_matches");

  long m0 = *mallocs, f0 = *frees;
  int err;
  PCRE2_SIZE off;
  pcre2_code *re = pcre2_compile((PCRE2_SPTR) "(\\w+)@(\\w+)\\.com", PCRE2_ZERO_TERMINATED, 0,
                                 &err, &off, NULL);
  CHECK(re != NULL);
  CHECK(*compiles == 1);
  CHECK(*mallocs > m0);
  pcre2_match_data *md = pcre2_match_data_create_from_pattern(re, NULL);
  const char *s = "mail bob@example.com now";
  int rc = pcre2_match(re, (PCRE2_SPTR)s, strlen(s), 0, 0, md, NULL);
  CHECK(rc == 3);
  CHECK(*matches == 1);
  printf("compile and match under the interposed allocator: rc %d at %zu..%zu\n", rc,
         (size_t)pcre2_get_ovector_pointer(md)[0], (size_t)pcre2_get_ovector_pointer(md)[1]);

  long before = *matches;
  PCRE2_UCHAR out[64];
  PCRE2_SIZE olen = sizeof out;
  rc = pcre2_substitute(re, (PCRE2_SPTR)s, strlen(s), 0, 0, md, NULL, (PCRE2_SPTR) "<$2>", 4, out,
                        &olen);
  printf("substitute: %d \"%.*s\"\n", rc, rc > 0 ? (int)olen : 0, (char *)out);
  /* 1 with libpcre2, 0 with cg-pcre2 (ABI-046). */
  long inner = *matches - before;
  fprintf(stderr, "pcre2_substitute's calls of the interposed pcre2_match_8: %ld\n", inner);
  if (inner != (is_cg_pcre2() ? 0 : 1))
    FAIL("pcre2_substitute called the interposed pcre2_match_8 %ld time(s)", inner);

  CHECK(pcre2_jit_compile(re, PCRE2_JIT_COMPLETE) == 0);
  rc = pcre2_jit_match(re, (PCRE2_SPTR)s, strlen(s), 0, 0, md, NULL);
  CHECK(rc == 3);
  printf("JIT match under the interposed allocator: %d\n", rc);
  pcre2_match_data_free(md);
  pcre2_code_free(re);
  CHECK(*frees > f0);
  printf("the interposed malloc and free were called: %s\n",
         *mallocs > m0 && *frees > f0 ? "yes" : "no");
  return report();
}
