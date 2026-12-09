/* tests/robustness/robust.h: the robustness tests' shared helpers
(tests/robustness/run.sh). Each test runs once against Wolfi's libpcre2
and once against cg-pcre2, and run.sh compares the two runs' stdout line
by line. So stdout carries only what both libraries must agree on, and
stderr carries what may differ (counts, the library's name).

FAIL lines are a test's own failures under either library: an error
libpcre2 never returns there, a block lost, a wrong answer. The exit
status is their count. */
#ifndef CG_PCRE2_TESTS_ROBUSTNESS_H
#define CG_PCRE2_TESTS_ROBUSTNESS_H

#ifndef PCRE2_CODE_UNIT_WIDTH
#define PCRE2_CODE_UNIT_WIDTH 8
#endif
#include <pcre2.h>

#include <stdio.h>
#include <string.h>

static int failures;

#define FAIL(...)                                                   \
  do {                                                              \
    printf("FAIL ");                                                \
    printf(__VA_ARGS__);                                            \
    printf(" (%s:%d)\n", __FILE__, __LINE__);                       \
    failures++;                                                     \
  } while (0)

#define CHECK(cond)                                                 \
  do {                                                              \
    if (!(cond)) FAIL("%s", #cond);                                 \
  } while (0)

/* Names the library on stderr, so run.sh can tell that each run loaded
   the one it meant to (ABI-001: cg-pcre2's version string says so). */
static inline void say_library(void) {
  char v[128];
  if (pcre2_config(PCRE2_CONFIG_VERSION, v) < 0) strcpy(v, "?");
  fprintf(stderr, "library: %s\n", v);
  fflush(stderr);
}

static inline int is_cg_pcre2(void) {
  char v[128];
  if (pcre2_config(PCRE2_CONFIG_VERSION, v) < 0) return 0;
  return strstr(v, "(cg)") != NULL;
}

static inline int report(void) {
  printf("%s: %d failure(s)\n", failures ? "FAIL" : "PASS", failures);
  return failures;
}

#endif
