/* tests/abi/hardened.c: the hardened limits profile through include/pcre2.h
(ci/abi.sh, design 7, #206). A library built with
`CG_PCRE2_CARGO_FEATURES=cg-pcre2-capi/hardened sh ci/abi.sh` reports lower
match-time limits from pcre2_config, as a libpcre2 configured with lower
--with-match-limit and --with-heap-limit values does (the depth limit
follows the match limit, configure's default), and a NULL or fresh match
context starts from them. On a default
build it prints a SKIP line (after checking upstream's values). Every check
prints a line; the exit status is the number of failures. */

#define PCRE2_CODE_UNIT_WIDTH 8
#include <pcre2.h>

#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

#include "check.h"

static uint32_t config(uint32_t what) {
  uint32_t n = 0;
  if (pcre2_config(what, &n) != 0) {
    return 0;
  }
  return n;
}

/* Compiled for the backtracking matcher (CG_PCRE2_EXTRA_NO_LINEAR): the linear
   engine would take these regular patterns and never trip a limit. */
static pcre2_code *compile(const char *pattern, uint32_t options) {
  int err;
  PCRE2_SIZE off;
  pcre2_compile_context *cc = pcre2_compile_context_create(NULL);
  if (cc == NULL ||
      pcre2_set_compile_extra_options(cc, CG_PCRE2_EXTRA_NO_LINEAR) != 0) {
    pcre2_compile_context_free(cc);
    return NULL;
  }
  pcre2_code *re = pcre2_compile((PCRE2_SPTR)pattern, PCRE2_ZERO_TERMINATED,
                                 options, &err, &off, cc);
  pcre2_compile_context_free(cc);
  return re;
}

static int run(const pcre2_code *re, const char *subject, size_t len,
               pcre2_match_context *mc) {
  if (re == NULL) {
    return 1;
  }
  pcre2_match_data *md = pcre2_match_data_create_from_pattern(re, NULL);
  if (md == NULL) {
    return 1;
  }
  int rc = pcre2_match(re, (PCRE2_SPTR)subject, len, 0, 0, md, mc);
  pcre2_match_data_free(md);
  return rc;
}

int main(void) {
  uint32_t match = config(PCRE2_CONFIG_MATCHLIMIT);
  uint32_t depth = config(PCRE2_CONFIG_DEPTHLIMIT);
  uint32_t heap = config(PCRE2_CONFIG_HEAPLIMIT);
  printf("     limits: match %u, depth %u, heap %u KiB\n", (unsigned)match,
         (unsigned)depth, (unsigned)heap);
  CHECK(config(PCRE2_CONFIG_PARENSLIMIT) == 250);
  if (match == 10000000) {
    /* A default build: every value is upstream's. */
    CHECK(depth == 10000000 && heap == 20000000);
    printf("SKIP hardened not a hardened build\n");
    return failures;
  }
  CHECK(match == 1000000);
  CHECK(depth == 1000000);
  CHECK(heap == 131072);

  /* (a+)+b on 20 "a"s and "cb": about 2^20 match calls before no match,
     more than the hardened 1,000,000 and fewer than 5,000,000. */
  static const char cat[] = "aaaaaaaaaaaaaaaaaaaacb";
  size_t catlen = sizeof cat - 1;
  pcre2_code *re = compile("(a+)+b", 0);
  CHECK(re != NULL);
  pcre2_match_context *mc = pcre2_match_context_create(NULL);
  CHECK(mc != NULL);
  /* A NULL and a fresh match context both start from the hardened limit,
     which trips where upstream's default 10,000,000 does not. */
  CHECK(run(re, cat, catlen, NULL) == PCRE2_ERROR_MATCHLIMIT);
  CHECK(run(re, cat, catlen, mc) == PCRE2_ERROR_MATCHLIMIT);
  CHECK(pcre2_set_match_limit(mc, 10000000) == 0);
  CHECK(run(re, cat, catlen, mc) == PCRE2_ERROR_NOMATCH);
  /* The setter raises the limit above the build default, as upstream. */
  CHECK(pcre2_set_match_limit(mc, 5000000) == 0);
  CHECK(run(re, cat, catlen, mc) == PCRE2_ERROR_NOMATCH);
  pcre2_code_free(re);

  /* Negative: (*LIMIT_MATCH=) only lowers, so 5,000,000 does not lift the
     hardened 1,000,000. */
  re = compile("(*LIMIT_MATCH=5000000)(a+)+b", 0);
  uint32_t info = 0;
  CHECK(re != NULL &&
        pcre2_pattern_info(re, PCRE2_INFO_MATCHLIMIT, &info) == 0 &&
        info == 5000000);
  CHECK(run(re, cat, catlen, NULL) == PCRE2_ERROR_MATCHLIMIT);
  pcre2_code_free(re);

  /* The heap limit: each iteration of the group sets 50 captures, whose
     undo trail passes the hardened 128 MiB in 100,000 iterations, far
     below the match limit; a tenth of the subject fits. */
  char pattern[4 + 50 * 3 + 6];
  char *p = pattern;
  memcpy(p, "^(?:", 4);
  p += 4;
  for (int i = 0; i < 50; i++, p += 3) {
    memcpy(p, "(a)", 3);
  }
  memcpy(p, "|z)*c", 6);
  size_t biglen = (size_t)50 * 100000;
  char *big = malloc(biglen);
  CHECK(big != NULL);
  if (big != NULL) {
    memset(big, 'a', biglen);
    re = compile(pattern, PCRE2_NO_AUTO_POSSESS | PCRE2_NO_START_OPTIMIZE);
    CHECK(re != NULL);
    CHECK(run(re, big, biglen, NULL) == PCRE2_ERROR_HEAPLIMIT);
    CHECK(run(re, big, biglen / 10, NULL) == PCRE2_ERROR_NOMATCH);
    pcre2_code_free(re);
    free(big);
  }

  /* Negative: a heap limit of 0 KiB is the documented error, never a short
     buffer. */
  re = compile("a.*b", 0);
  CHECK(pcre2_set_heap_limit(mc, 0) == 0);
  CHECK(run(re, "axxxxxxxxxb", 11, mc) == PCRE2_ERROR_HEAPLIMIT);
  pcre2_code_free(re);
  pcre2_match_context_free(mc);
  return failures;
}
