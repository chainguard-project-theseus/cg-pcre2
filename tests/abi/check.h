/* The C ABI tests' shared check helper (design 8): CHECK prints one
"ok"/"FAIL" line per condition and counts the failures, and report() prints
the summary and returns the count, which main returns as the exit status.
Included by each test as its own copy: every test is one translation unit,
so `failures` is per test. ci/abi.sh compiles only the *.c files. */
#ifndef CG_PCRE2_TESTS_ABI_CHECK_H
#define CG_PCRE2_TESTS_ABI_CHECK_H

#include <stdio.h>

static int failures;

/* PCRE2_CONFIG_JITTARGET: cg-pcre2 maps native code on aarch64 and on x86-64
   Linux (design 4.7; ci/abi.sh builds with the default features, `jit`
   and `x86-jit`). The string is static: an x86-64 processor without BMI1
   reports it too and maps no code. */
#if defined(__aarch64__)
#define CG_PCRE2_JITTARGET "cg-pcre2 aarch64 (native code)"
#elif defined(__x86_64__) && defined(__linux__)
#define CG_PCRE2_JITTARGET "cg-pcre2 x86-64 (native code)"
#else
#define CG_PCRE2_JITTARGET "cg-pcre2 (no machine code)"
#endif

#define CHECK(cond)                                                    \
  do {                                                                 \
    if (cond) {                                                        \
      printf("ok   %s\n", #cond);                                      \
    } else {                                                           \
      printf("FAIL %s (%s:%d)\n", #cond, __FILE__, __LINE__);          \
      failures++;                                                      \
    }                                                                  \
  } while (0)

/* static inline, so a test that never calls it (hardened.c) builds under
   -Wunused-function -Werror. */
static inline int report(void) {
  printf("%s: %d failure(s)\n", failures ? "FAIL" : "PASS", failures);
  return failures;
}

#endif
