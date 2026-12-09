/* tests/abi/linear.c: the linear-time engine through include/pcre2.h
(ci/abi.sh, design 4.4). A catastrophic regular pattern finishes on the
linear engine where the backtracking matcher trips the match limit, the
number of alternatives does not count against a small limit (#243), and
CG_PCRE2_EXTRA_NO_LINEAR, cg-pcre2's own extra compile option, opts out. Every
check prints a line; the exit status is the number of failures. */

#define PCRE2_CODE_UNIT_WIDTH 8
#include <pcre2.h>

#include <stdint.h>
#include <stdio.h>
#include <string.h>

#include "check.h"

static pcre2_code *compile(const char *pattern, uint32_t extra) {
  int err;
  PCRE2_SIZE off;
  pcre2_compile_context *cc = pcre2_compile_context_create(NULL);
  if (cc == NULL || pcre2_set_compile_extra_options(cc, extra) != 0) {
    return NULL;
  }
  pcre2_code *re = pcre2_compile((PCRE2_SPTR)pattern, PCRE2_ZERO_TERMINATED,
                                 0, &err, &off, cc);
  pcre2_compile_context_free(cc);
  return re;
}

int main(void) {
  static char subject[30003];
  memset(subject, 'a', 30000);
  memcpy(subject + 30000, "cb", 3);

  pcre2_match_context *mc = pcre2_match_context_create(NULL);
  CHECK(mc != NULL && pcre2_set_match_limit(mc, 1000) == 0);

  /* Default: the linear engine: no "a" before the "b", so no match, and no
     limit error. */
  pcre2_code *re = compile("(a+)+b", 0);
  CHECK(re != NULL);
  pcre2_match_data *md = pcre2_match_data_create_from_pattern(re, NULL);
  int rc = pcre2_match(re, (PCRE2_SPTR)subject, 30002, 0, 0, md, mc);
  PCRE2_SIZE *ov = pcre2_get_ovector_pointer(md);
  CHECK(rc == PCRE2_ERROR_NOMATCH);
  /* Captures as the backtracking matcher reports them. */
  rc = pcre2_match(re, (PCRE2_SPTR)"aab", 3, 0, 0, md, NULL);
  CHECK(rc == 2 && ov[0] == 0 && ov[1] == 3 && ov[2] == 0 && ov[3] == 2);
  pcre2_match_data_free(md);
  pcre2_code_free(re);

  /* Opted out: the backtracking matcher, which trips the limit. */
  re = compile("(a+)+b", CG_PCRE2_EXTRA_NO_LINEAR);
  CHECK(re != NULL);
  uint32_t extra = 0;
  CHECK(pcre2_pattern_info(re, PCRE2_INFO_EXTRAOPTIONS, &extra) == 0 &&
        extra == CG_PCRE2_EXTRA_NO_LINEAR);
  md = pcre2_match_data_create_from_pattern(re, NULL);
  rc = pcre2_match(re, (PCRE2_SPTR)subject, 30002, 0, 0, md, mc);
  CHECK(rc == PCRE2_ERROR_MATCHLIMIT);
  rc = pcre2_match(re, (PCRE2_SPTR)"aab", 3, 0, 0, md, NULL);
  CHECK(rc == 2);
  pcre2_match_data_free(md);
  pcre2_code_free(re);

  /* A CRS-like alternation of n words under ModSecurity's SecPcreMatchLimit
     1000 (#243): no limit error just because n reaches the limit. The
     subject starts none of the words, so libpcre2 answers in a few steps;
     cg-pcre2 answers on the linear engine. */
  static const int counts[] = {999, 1000, 2000};
  for (size_t i = 0; i < sizeof counts / sizeof counts[0]; i++) {
    static char pattern[32768];
    size_t len = (size_t)snprintf(pattern, sizeof pattern, "(?i)\\b(?:");
    for (int w = 0; w < counts[i] && len < sizeof pattern; w++) {
      len += (size_t)snprintf(pattern + len, sizeof pattern - len, "%sword%d",
                              w > 0 ? "|" : "", w);
    }
    if (len < sizeof pattern) {
      snprintf(pattern + len, sizeof pattern - len, ")\\b");
    }
    printf("%d words:\n", counts[i]);
    re = compile(pattern, 0);
    CHECK(re != NULL);
    md = pcre2_match_data_create_from_pattern(re, NULL);
    rc = pcre2_match(re, (PCRE2_SPTR) "OWASP CRS test agent", 20, 0, 0, md,
                     mc);
    CHECK(rc == PCRE2_ERROR_NOMATCH);
    rc = pcre2_match(re, (PCRE2_SPTR) "a Word998 b", 11, 0, 0, md, mc);
    ov = pcre2_get_ovector_pointer(md);
    CHECK(rc == 1 && ov[0] == 2 && ov[1] == 9);
    pcre2_match_data_free(md);
    pcre2_code_free(re);
  }

  /* A catastrophic branch among 1000 words, (x+x+)+y: still linear under
     the small limit on a subject its worst case covers (6,904 NFA states
     over 100 positions, within either profile's default match limit).
     On 30,000 units the worst case at one position passes the limit, so
     the backtracking matcher runs the call and trips it, as libpcre2 does
     (#371). Negative: a limit of 0 trips, as on libpcre2. */
  {
    static char pattern[32768];
    size_t len = (size_t)snprintf(pattern, sizeof pattern, "(?:(x+x+)+y");
    for (int w = 0; w < 1000 && len < sizeof pattern; w++) {
      len += (size_t)snprintf(pattern + len, sizeof pattern - len, "|word%d", w);
    }
    if (len < sizeof pattern) {
      snprintf(pattern + len, sizeof pattern - len, ")");
    }
    re = compile(pattern, 0);
    CHECK(re != NULL);
    md = pcre2_match_data_create_from_pattern(re, NULL);
    static char xs[30000];
    memset(xs, 'x', sizeof xs);
    rc = pcre2_match(re, (PCRE2_SPTR)xs, 100, 0, 0, md, mc);
    CHECK(rc == PCRE2_ERROR_NOMATCH);
    rc = pcre2_match(re, (PCRE2_SPTR)xs, sizeof xs, 0, 0, md, mc);
    CHECK(rc == PCRE2_ERROR_MATCHLIMIT);
    CHECK(pcre2_set_match_limit(mc, 0) == 0);
    rc = pcre2_match(re, (PCRE2_SPTR) "word1", 5, 0, 0, md, mc);
    CHECK(rc == PCRE2_ERROR_MATCHLIMIT);
    pcre2_match_data_free(md);
    pcre2_code_free(re);
  }

  /* #2497: a JIT-compiled alternation under a match limit of 2 and a heap
     limit below its cache bound (50,000 KiB) matches on every call, as
     without pcre2_jit_compile; its first 8 calls returned
     PCRE2_ERROR_MATCHLIMIT. */
  {
    pcre2_match_context *low = pcre2_match_context_create(NULL);
    CHECK(low != NULL && pcre2_set_match_limit(low, 2) == 0 &&
          pcre2_set_heap_limit(low, 50000) == 0);
    for (int jit = 0; jit < 2; jit++) {
      re = compile("x|y|z", 0);
      CHECK(re != NULL);
      if (jit) {
        CHECK(pcre2_jit_compile(re, PCRE2_JIT_COMPLETE) == 0);
      }
      md = pcre2_match_data_create_from_pattern(re, NULL);
      int matched = 0;
      for (int i = 0; i < 12; i++) {
        matched += pcre2_match(re, (PCRE2_SPTR) "z", 1, 0, 0, md, low) == 1;
      }
      printf("jit %d:\n", jit);
      CHECK(matched == 12);
      pcre2_match_data_free(md);
      pcre2_code_free(re);
    }
    pcre2_match_context_free(low);
  }

  /* Negative: the bit next to it is still an unknown extra option. */
  CHECK(compile("a", CG_PCRE2_EXTRA_NO_LINEAR << 1) == NULL);

  pcre2_match_context_free(mc);
  return report();
}
