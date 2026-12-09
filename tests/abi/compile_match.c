/* tests/abi/compile_match.c: pcre2_compile, pcre2_match and the code and
match data objects through include/pcre2.h (ci/abi.sh): real compiles and
matches with their ovectors, and the argument checks, each of which must
return upstream's code and write nothing it should not. Every check prints a
line; the exit status is the number of failures. */

#define PCRE2_CODE_UNIT_WIDTH 8
#include <pcre2.h>

#include <stdint.h>
#include <stdio.h>
#include <string.h>

#include "check.h"

#define SENTINEL ((PCRE2_SIZE)0x5a5a)

static void compile(void) {
  int err = -7;
  PCRE2_SIZE off = 99;

  pcre2_code *re;

  /* Success: errorcode 100 ("no error") and offset 0. */
  re = pcre2_compile((PCRE2_SPTR) "a+b", 3, 0, &err, &off, NULL);
  CHECK(re != NULL && err == 100 && off == 0);
  pcre2_code_free(re);
  err = -7, off = 99;
  re = pcre2_compile((PCRE2_SPTR) "a+b", PCRE2_ZERO_TERMINATED, PCRE2_UTF, &err,
                     &off, NULL);
  CHECK(re != NULL && err == 100 && off == 0);
  pcre2_code_free(re);
  /* NULL with length 0 is the empty pattern. */
  err = -7;
  re = pcre2_compile(NULL, 0, 0, &err, &off, NULL);
  CHECK(re != NULL && err == 100);
  pcre2_code_free(re);

  /* Negative: invalid UTF-8 in the pattern is upstream's UTF8_ERRn code at
     the offset of the bad sequence. */
  err = -7, off = 99;
  CHECK(pcre2_compile((PCRE2_SPTR) "ab\xff" "c", 4, PCRE2_UTF, &err, &off,
                      NULL) == NULL &&
        err == PCRE2_ERROR_UTF8_ERR21 && off == 2);
  err = -7, off = 99;
  CHECK(pcre2_compile((PCRE2_SPTR) "(*UTF)abc\xc3", PCRE2_ZERO_TERMINATED, 0,
                      &err, &off, NULL) == NULL &&
        err == PCRE2_ERROR_UTF8_ERR1 && off == 9);

  /* Negative: a compiled size over max_pattern_compiled_length is error 201
     at offset 0. */
  pcre2_compile_context *cc = pcre2_compile_context_create(NULL);
  CHECK(cc != NULL && pcre2_set_max_pattern_compiled_length(cc, 10) == 0);
  err = -7, off = 99;
  CHECK(pcre2_compile((PCRE2_SPTR) "(a|b)+c", 7, 0, &err, &off, cc) == NULL &&
        err == PCRE2_ERROR_PATTERN_COMPILED_SIZE_TOO_BIG && off == 0);
  CHECK(pcre2_set_max_pattern_compiled_length(cc, 1u << 20) == 0);
  re = pcre2_compile((PCRE2_SPTR) "(a|b)+c", 7, 0, &err, &off, cc);
  CHECK(re != NULL && err == 100);
  pcre2_code_free(re);
  pcre2_compile_context_free(cc);

  /* Negative: upstream's NULL rules. */
  err = -7, off = 99;
  CHECK(pcre2_compile(NULL, 3, 0, &err, &off, NULL) == NULL &&
        err == PCRE2_ERROR_NULL_PATTERN && off == 0);
  err = -7;
  CHECK(pcre2_compile((PCRE2_SPTR) "a", 1, 0, &err, NULL, NULL) == NULL &&
        err == PCRE2_ERROR_NULL_ERROROFFSET);
  off = 99;
  CHECK(pcre2_compile((PCRE2_SPTR) "a", 1, 0, NULL, &off, NULL) == NULL &&
        off == 0);
  CHECK(pcre2_compile(NULL, 3, 0, NULL, NULL, NULL) == NULL);

  /* Negative: undefined option bits (117), LITERAL with an option it does
     not allow (192); NULL pattern is checked before the options. */
  err = -7, off = 99;
  CHECK(pcre2_compile((PCRE2_SPTR) "a", 1, 0x10000000u, &err, &off, NULL) ==
            NULL &&
        err == PCRE2_ERROR_BAD_OPTIONS && off == 0);
  CHECK(pcre2_compile((PCRE2_SPTR) "a", 1, PCRE2_LITERAL | PCRE2_EXTENDED,
                      &err, &off, NULL) == NULL &&
        err == PCRE2_ERROR_BAD_LITERAL_OPTIONS);
  CHECK(pcre2_compile(NULL, 3, 0x10000000u, &err, &off, NULL) == NULL &&
        err == PCRE2_ERROR_NULL_PATTERN);

  /* Copies and frees of NULL. */
  CHECK(pcre2_code_copy(NULL) == NULL);
  CHECK(pcre2_code_copy_with_tables(NULL) == NULL);
  pcre2_code_free(NULL);
}

static int ovector_untouched(pcre2_match_data *md) {
  PCRE2_SIZE *ov = pcre2_get_ovector_pointer(md);
  uint32_t n = pcre2_get_ovector_count(md);
  for (uint32_t i = 0; i < 2 * n; i++)
    if (ov[i] != SENTINEL) return 0;
  return 1;
}

static void match(void) {
  pcre2_match_data *md = pcre2_match_data_create(3, NULL);
  pcre2_match_data *other = pcre2_match_data_create(1, NULL);
  /* A foreign object passed as the code: readable, but not a code object. */
  const pcre2_code *foreign = (const pcre2_code *)other;
  uint64_t zeros[8] = {0};
  const pcre2_code *fake = (const pcre2_code *)zeros;
  PCRE2_SPTR s = (PCRE2_SPTR) "abc";

  CHECK(md != NULL && other != NULL);
  PCRE2_SIZE *ov = pcre2_get_ovector_pointer(md);
  for (int i = 0; i < 6; i++) ov[i] = SENTINEL;

  /* Accessors on a fresh block. */
  CHECK(pcre2_get_ovector_count(md) == 3);
  CHECK(pcre2_get_startchar(md) == 0);
  CHECK(pcre2_get_mark(md) == NULL);
  CHECK(pcre2_get_match_data_size(md) >= 6 * sizeof(PCRE2_SIZE));
  CHECK(pcre2_get_match_data_heapframes_size(md) == 0);
  CHECK(pcre2_match_data_create_from_pattern(NULL, NULL) == NULL);
  CHECK(pcre2_match_data_create_from_pattern(foreign, NULL) == NULL);

  /* Negative: NULL arguments. */
  CHECK(pcre2_match(fake, s, 3, 0, 0, NULL, NULL) == PCRE2_ERROR_NULL);
  CHECK(pcre2_match(NULL, s, 3, 0, 0, md, NULL) == PCRE2_ERROR_NULL);
  CHECK(pcre2_match(fake, NULL, 3, 0, 0, md, NULL) == PCRE2_ERROR_NULL);
  CHECK(pcre2_match(fake, NULL, PCRE2_ZERO_TERMINATED, 0, 0, md, NULL) ==
        PCRE2_ERROR_NULL);

  /* Negative: undefined option bits, checked before the offset and the
     code's magic. */
  CHECK(pcre2_match(fake, s, 3, 0, PCRE2_SUBSTITUTE_GLOBAL, md, NULL) ==
        PCRE2_ERROR_BADOPTION);
  CHECK(pcre2_match(fake, s, 3, 9, 0x80000000u | 0x00800000u, md, NULL) ==
        PCRE2_ERROR_BADOPTION);

  /* Negative: start_offset > length, checked before the code's magic. */
  CHECK(pcre2_match(fake, s, 3, 4, 0, md, NULL) == PCRE2_ERROR_BADOFFSET);
  CHECK(pcre2_match(fake, s, PCRE2_ZERO_TERMINATED, 4, 0, md, NULL) ==
        PCRE2_ERROR_BADOFFSET);
  CHECK(pcre2_match(fake, NULL, 0, 1, 0, md, NULL) == PCRE2_ERROR_BADOFFSET);

  /* Negative: foreign pointers as the code. */
  CHECK(pcre2_match(fake, s, 3, 3, 0, md, NULL) == PCRE2_ERROR_BADMAGIC);
  CHECK(pcre2_match(foreign, s, PCRE2_ZERO_TERMINATED, 0, PCRE2_NOTBOL, md,
                    NULL) == PCRE2_ERROR_BADMAGIC);

  /* Nothing was written to the ovector, and the accessors are unchanged. */
  CHECK(ovector_untouched(md));
  CHECK(pcre2_get_startchar(md) == 0);
  CHECK(pcre2_get_mark(md) == NULL);

  pcre2_match_data_free(other);
  pcre2_match_data_free(md);
  pcre2_match_data_free(NULL);
}

/* Real matches: the ovector, the return code, startchar, and no-match. */
static void matches(void) {
  int err;
  PCRE2_SIZE off;
  pcre2_code *re =
      pcre2_compile((PCRE2_SPTR) "(a|b)+(c)?d", PCRE2_ZERO_TERMINATED, 0, &err,
                    &off, NULL);
  pcre2_match_data *md = pcre2_match_data_create_from_pattern(re, NULL);
  pcre2_match_data *small = pcre2_match_data_create(1, NULL);
  CHECK(re != NULL && md != NULL && small != NULL);
  PCRE2_SIZE *ov = pcre2_get_ovector_pointer(md);

  CHECK(pcre2_get_ovector_count(md) == 3);
  CHECK(pcre2_match(re, (PCRE2_SPTR) "xxabd", 5, 0, 0, md, NULL) == 2);
  CHECK(ov[0] == 2 && ov[1] == 5 && ov[2] == 3 && ov[3] == 4);
  CHECK(ov[4] == PCRE2_UNSET && ov[5] == PCRE2_UNSET);
  CHECK(pcre2_get_startchar(md) == 2);
  CHECK(pcre2_match(re, (PCRE2_SPTR) "acd", PCRE2_ZERO_TERMINATED, 0, 0, md,
                    NULL) == 3);
  CHECK(ov[0] == 0 && ov[1] == 3 && ov[4] == 1 && ov[5] == 2);
  /* The pairs do not all fit: rc 0, pair 0 written. */
  CHECK(pcre2_match(re, (PCRE2_SPTR) "acd", 3, 0, 0, small, NULL) == 0);
  CHECK(pcre2_get_ovector_pointer(small)[1] == 3);
  /* No match leaves the ovector alone. */
  ov[0] = SENTINEL;
  CHECK(pcre2_match(re, (PCRE2_SPTR) "abc", 3, 0, 0, md, NULL) ==
        PCRE2_ERROR_NOMATCH);
  CHECK(ov[0] == SENTINEL);
  /* A start offset. */
  CHECK(pcre2_match(re, (PCRE2_SPTR) "ad bd", 5, 2, 0, md, NULL) == 2);
  CHECK(ov[0] == 3 && ov[1] == 5);
  pcre2_code_free(re);

  /* \K moves the reported start but not startchar. */
  re = pcre2_compile((PCRE2_SPTR) "ab\\Kc", PCRE2_ZERO_TERMINATED, 0, &err,
                     &off, NULL);
  CHECK(re != NULL);
  CHECK(pcre2_match(re, (PCRE2_SPTR) "xabc", 4, 0, 0, md, NULL) == 1);
  CHECK(ov[0] == 3 && ov[1] == 4 && pcre2_get_startchar(md) == 1);
  pcre2_code_free(re);

  /* UTF: offsets in code units; a bad subject is a UTF error. */
  re = pcre2_compile((PCRE2_SPTR) "\\x{e9}.", PCRE2_ZERO_TERMINATED, PCRE2_UTF,
                     &err, &off, NULL);
  CHECK(re != NULL);
  CHECK(pcre2_match(re, (PCRE2_SPTR) "a\xc3\xa9\xe2\x82\xac", 6, 0, 0, md,
                    NULL) == 1);
  CHECK(ov[0] == 1 && ov[1] == 6);
  CHECK(pcre2_match(re, (PCRE2_SPTR) "a\xff", 2, 0, 0, md, NULL) ==
        PCRE2_ERROR_UTF8_ERR21);
  pcre2_code_free(re);

  /* Negative: a match limit that must trip. The subject has the required
     "b", so the start-of-match optimizations let the attempt run. The
     pattern is regular, so it opts out of the linear engine, which would
     not trip (tests/abi/linear.c). */
  pcre2_compile_context *cc = pcre2_compile_context_create(NULL);
  CHECK(cc != NULL &&
        pcre2_set_compile_extra_options(cc, CG_PCRE2_EXTRA_NO_LINEAR) == 0);
  re = pcre2_compile((PCRE2_SPTR) "(a+)+b", PCRE2_ZERO_TERMINATED, 0, &err,
                     &off, cc);
  pcre2_compile_context_free(cc);
  pcre2_match_context *mc = pcre2_match_context_create(NULL);
  CHECK(re != NULL && mc != NULL && pcre2_set_match_limit(mc, 1000) == 0);
  ov[0] = SENTINEL;
  CHECK(pcre2_match(re, (PCRE2_SPTR) "aaaaaaaaaaaaaaaaaaaaaaaaaaaaaacb", 32, 0,
                    0, md, mc) == PCRE2_ERROR_MATCHLIMIT);
  CHECK(ov[0] == SENTINEL);
  pcre2_match_context_free(mc);
  pcre2_code_free(re);

  pcre2_match_data_free(small);
  pcre2_match_data_free(md);
}

int main(void) {
  compile();
  match();
  matches();
  return report();
}
