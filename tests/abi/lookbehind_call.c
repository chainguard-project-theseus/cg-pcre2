/* tests/abi/lookbehind_call.c: a lookbehind that calls a group or refers
back to one, after an inline setting, under PCRE2_ANCHORED (ci/abi.sh,
ABI-060, #1591).

libpcre2 10.49 stores an inline setting as META_OPTIONS and the options word
in its parsed pattern. That word holds PCRE2_ANCHORED (0x80000000), so it can
read as META_END (no other bit set) or as the called group's META_CAPTURE
(META_CAPTURE | n, with PCRE2_UTF (0x00080000) and options worth n set, where
n is the group the lookbehind calls or refers back to). To measure that
group, get_branchlength scans the parsed pattern for the group and stops at
that word, so it measures the wrong place: a wrong PCRE2_INFO_MAXLOOKBEHIND
and a lookbehind that fails, internal error 190 (#724), or a lookbehind
that should fail with error 125 compiling. cg-pcre2 measures the group: the
same answer with and without PCRE2_ANCHORED. Each row compiles a pattern, reads
PCRE2_INFO_MAXLOOKBEHIND, and matches `abab` at offset 2 before and after
pcre2_jit_compile. On cg-pcre2 every row gives `want`; built against
Wolfi's libpcre2 (cc -DUPSTREAM ... -lpcre2-8) it gives `up`, so every
check passes there too. Every check prints a line; the exit status is the
number of failures. */

#define PCRE2_CODE_UNIT_WIDTH 8
#include <pcre2.h>

#include <stdint.h>
#include <stdio.h>
#include <string.h>

#include "check.h"

#define A PCRE2_ANCHORED
#define NM PCRE2_ERROR_NOMATCH
#define U PCRE2_UTF

/* compile: a compile error code, or 0 for none; lookbehind: the
   MAXLOOKBEHIND value; rc and end: the match's result and end offset, the
   same before and after JIT compilation. */
struct answer {
  int compile;
  uint32_t lookbehind;
  int rc;
  size_t end;
};

struct row {
  const char *pattern;
  uint32_t options;
  struct answer want, up;
};

static const struct row rows[] = {
    /* The issue's case: a called group of no characters. */
    {"(?>(?a))(?<=(?1))()", 0, {0, 0, 2, 2}, {0, 0, 2, 2}},
    {"(?>(?a))(?<=(?1))()", A, {0, 0, 2, 2}, {0, 1, 2, 2}},
    /* Two characters: upstream's lookbehind is one, so it fails. */
    {"(?>(?a))(?<=(?1))(ab)", 0, {0, 2, 2, 4}, {0, 2, 2, 4}},
    {"(?>(?a))(?<=(?1))(ab)", A, {0, 2, 2, 4}, {0, 1, NM, 0}},
    {"(?a:)(?<=(?1))(ab)", A, {0, 2, 2, 4}, {0, 1, NM, 0}},
    /* Another option as well changes the word. */
    {"(?>(?a))(?<=(?1))(ab)", A | PCRE2_CASELESS, {0, 2, 2, 4}, {0, 2, 2, 4}},
    {"(?<=(?1))(ab)", A, {0, 2, 2, 4}, {0, 2, 2, 4}},
    /* A setting at the top level: internal error 190 (#724). */
    {"(?a)(?<=(?1))(ab)", A, {0, 2, 2, 4}, {190, 0, 0, 0}},
    {"(?r)(?<=(?1))(ab)", A, {0, 2, 2, 4}, {190, 0, 0, 0}},
    {"(?-i)(?<=(?1))(ab)", A | PCRE2_CASELESS, {0, 2, 2, 4}, {190, 0, 0, 0}},
    /* (?-i) puts the word back to PCRE2_ANCHORED alone: 190 above. With
       PCRE2_UTF, (?i) makes the word META_CAPTURE | 8, group 8's. */
    {"(?>(?i))(?<=(?8))()()()()()()()(ab)", U, {0, 2, 9, 4}, {0, 2, 9, 4}},
    {"(?>(?i))(?<=(?8))()()()()()()()(ab)", A | U, {0, 2, 9, 4}, {0, 1, NM, 0}},
    {"(*UTF)(?i)(?<=(?8))()()()()()()()(ab)", A, {0, 2, 9, 4}, {190, 0, 0, 0}},
    /* The word is group 8's META_CAPTURE, but the lookbehind calls group 1,
       so upstream measures the right group. */
    {"(?>(?i))(?<=(?1))(ab)", A | U, {0, 2, 2, 4}, {0, 2, 2, 4}},
    /* A back reference: \1 is unset where the lookbehind runs, so no
       match on either library, but upstream's length is 1. */
    {"(?>(?a))(?<=\\1)(ab)", 0, {0, 2, NM, 0}, {0, 2, NM, 0}},
    {"(?>(?a))(?<=\\1)(ab)", A, {0, 2, NM, 0}, {0, 1, NM, 0}},
    {"(?a)(ab)(?<=\\1)", A, {0, 2, 2, 4}, {190, 0, 0, 0}},
    /* A called group whose length is not limited: error 125, but upstream
       measures from the setting and compiles it under PCRE2_ANCHORED. */
    {"(?>(?a))(?<=(?1))(x+)", 0, {125, 0, 0, 0}, {125, 0, 0, 0}},
    {"(?>(?a))(?<=(?1))(x+)", A, {125, 0, 0, 0}, {0, 1, NM, 0}},
};

#undef A
#undef NM
#undef U

#define NROWS (sizeof rows / sizeof rows[0])

int main(void) {
  size_t r;
  for (r = 0; r < NROWS; r++) {
    const struct row *w = &rows[r];
#ifdef UPSTREAM
    const struct answer *a = &w->up;
#else
    const struct answer *a = &w->want;
#endif
    int e, rc, k;
    PCRE2_SIZE eo;
    uint32_t lb = 0x5a5a5a5a;
    pcre2_code *re = pcre2_compile((PCRE2_SPTR)w->pattern, PCRE2_ZERO_TERMINATED,
                                   w->options, &e, &eo, NULL);
    printf("row %zu (%s, options %#x): compile %d\n", r, w->pattern,
           (unsigned)w->options, re == NULL ? e : 0);
    CHECK((re == NULL ? e : 0) == a->compile);
    if (re == NULL) continue;
    CHECK(pcre2_pattern_info(re, PCRE2_INFO_MAXLOOKBEHIND, &lb) == 0);
    printf("row %zu: MAXLOOKBEHIND %u\n", r, (unsigned)lb);
    CHECK(lb == a->lookbehind);
    pcre2_match_data *md = pcre2_match_data_create_from_pattern(re, NULL);
    /* 0: the interpreter; 1: pcre2_match on JIT code. */
    for (k = 0; k < 2; k++) {
      if (k == 1) CHECK(pcre2_jit_compile(re, PCRE2_JIT_COMPLETE) == 0);
      rc = pcre2_match(re, (PCRE2_SPTR) "abab", 4, 2, 0, md, NULL);
      printf("row %zu %s: rc %d\n", r, k == 0 ? "interp" : "jit", rc);
      CHECK(rc == a->rc);
      if (rc > 0) {
        PCRE2_SIZE *ov = pcre2_get_ovector_pointer(md);
        CHECK(ov[0] == 2 && ov[1] == a->end);
      }
    }
    pcre2_match_data_free(md);
    pcre2_code_free(re);
  }
  return report();
}
