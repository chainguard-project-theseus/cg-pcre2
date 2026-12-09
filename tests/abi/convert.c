/* tests/abi/convert.c: pcre2_pattern_convert through include/pcre2.h
(ci/abi.sh): POSIX basic and extended conversion in all three output modes
(caller buffer, length query, allocated, the last from the convert
context's allocator and freed with pcre2_converted_pattern_free); the
converted pattern compiles and matches. Negative: a short buffer is
PCRE2_ERROR_NOMEMORY and writes nothing past *blength (guard bytes),
invalid UTF, bad option words, NULL arguments, a length no buffer can
have, and frees of NULL and foreign pointers. Glob conversion is checked in
smoke.c. With -DUPSTREAM (leaving out the checks of what upstream leaves
undefined) it passes against libpcre2 10.49. Every check prints a line; the exit status is the number of
failures. */

#define PCRE2_CODE_UNIT_WIDTH 8
#include <pcre2.h>

#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

#include "check.h"

#define S(x) ((PCRE2_SPTR)(x))
#define SENTINEL ((PCRE2_SIZE)0x5a5a)

/* The counting allocator; memory_data points to one of these. */
struct counts {
  int mallocs;
  int frees;
};

static void *count_malloc(size_t size, void *data) {
  ((struct counts *)data)->mallocs++;
  return malloc(size);
}

static void count_free(void *block, void *data) {
  if (block != NULL) ((struct counts *)data)->frees++;
  free(block);
}

/* Compiles `pat` (of `len` units) and reports whether it matches `subj`. */
static int matches(PCRE2_SPTR pat, PCRE2_SIZE len, const char *subj) {
  int err;
  PCRE2_SIZE off;
  pcre2_code *re = pcre2_compile(pat, len, 0, &err, &off, NULL);
  if (re == NULL) {
    printf("compile: error %d at %d\n", err, (int)off);
    return -1;
  }
  pcre2_match_data *md = pcre2_match_data_create_from_pattern(re, NULL);
  int rc = pcre2_match(re, S(subj), strlen(subj), 0, 0, md, NULL);
  pcre2_match_data_free(md);
  pcre2_code_free(re);
  return rc > 0;
}

static void caller_buffer(void) {
  PCRE2_UCHAR buf[32];
  PCRE2_UCHAR *out = buf;
  PCRE2_SIZE len = sizeof buf;
  memset(buf, 0xaa, sizeof buf);
  CHECK(pcre2_pattern_convert(S("a+\\1b\\\\c|d[ab\\c]"), PCRE2_ZERO_TERMINATED,
                              PCRE2_CONVERT_POSIX_EXTENDED, &out, &len,
                              NULL) == 0 &&
        out == buf && len == 22);
  CHECK(memcmp(buf, "(*NUL)a+1b\\\\c|d[ab\\\\c]", 23) == 0);
  CHECK(buf[23] == 0xaa);

  /* Exactly long enough: the length plus the terminating zero. */
  memset(buf, 0xaa, sizeof buf);
  len = 13;
  CHECK(pcre2_pattern_convert(S("\\(a\\)\\1b"), 8, PCRE2_CONVERT_POSIX_BASIC,
                              &out, &len, NULL) == 0 &&
        len == 12 && memcmp(buf, "(*NUL)(a)\\1b", 13) == 0 && buf[13] == 0xaa);
  CHECK(matches(buf, len, "aab") == 1);
  CHECK(matches(buf, len, "a1b") == 0);
}

static void length_query(void) {
  PCRE2_SIZE len = SENTINEL;
  CHECK(pcre2_pattern_convert(S("^*abc"), PCRE2_ZERO_TERMINATED,
                              PCRE2_CONVERT_POSIX_BASIC, NULL, &len,
                              NULL) == 0 &&
        len == 12);
  len = SENTINEL;
  CHECK(pcre2_pattern_convert(NULL, 0, PCRE2_CONVERT_POSIX_EXTENDED, NULL,
                              &len, NULL) == 0 &&
        len == 6);
}

static void allocated(void) {
  struct counts counts = {0, 0};
  pcre2_general_context *gc =
      pcre2_general_context_create(count_malloc, count_free, &counts);
  pcre2_convert_context *cc = pcre2_convert_context_create(gc);
  CHECK(gc != NULL && cc != NULL && counts.mallocs == 2);

  PCRE2_UCHAR *out = NULL;
  PCRE2_SIZE len = SENTINEL;
  CHECK(pcre2_pattern_convert(S("(ab)c)d]"), PCRE2_ZERO_TERMINATED,
                              PCRE2_CONVERT_POSIX_EXTENDED, &out, &len,
                              cc) == 0 &&
        out != NULL && len == 16 && counts.mallocs == 3);
  CHECK(out != NULL && memcmp(out, "(*NUL)(ab)c\\)d\\]", 17) == 0);
  CHECK(out != NULL && matches(out, len, "Xabc)d]Y") == 1);
  pcre2_converted_pattern_free(out);
  CHECK(counts.frees == 1);

  /* Without a context the block comes from libc malloc. */
  out = NULL;
  CHECK(pcre2_pattern_convert(S("how.to how\\.to"), PCRE2_ZERO_TERMINATED,
                              PCRE2_CONVERT_POSIX_BASIC, &out, &len,
                              NULL) == 0 &&
        out != NULL && len == 20);
  CHECK(out != NULL && matches(out, len, "how\nto how.to") == 1);
  CHECK(out != NULL && matches(out, len, "howxto howxto") == 0);
  pcre2_converted_pattern_free(out);

  pcre2_convert_context_free(cc);
  pcre2_general_context_free(gc);
  CHECK(counts.mallocs == counts.frees);
}

/* Negative cases. */
static void refusals(void) {
  PCRE2_UCHAR buf[16];
  PCRE2_UCHAR *out = buf;
  PCRE2_SIZE len;

  /* A buffer one unit short: NOMEMORY at the pattern's end, nothing past
     *blength written. */
  for (PCRE2_SIZE n = 0; n <= 9; n++) {
    memset(buf, 0xaa, sizeof buf);
    len = n;
    int rc = pcre2_pattern_convert(S("a.b"), 3, PCRE2_CONVERT_POSIX_EXTENDED,
                                   &out, &len, NULL);
    int clean = 1;
    for (size_t i = n; i < sizeof buf; i++) clean &= buf[i] == 0xaa;
    if (rc != PCRE2_ERROR_NOMEMORY || len != 3 || !clean) {
      printf("FAIL short buffer %d: rc %d len %d\n", (int)n, rc, (int)len);
      failures++;
    }
  }
  printf("ok   short buffers 0..9\n");

  /* Invalid UTF: upstream's code and offset; the buffer is untouched. */
  memset(buf, 0xaa, sizeof buf);
  len = sizeof buf;
  CHECK(pcre2_pattern_convert(S("ab\xc3"), 3,
                              PCRE2_CONVERT_POSIX_BASIC | PCRE2_CONVERT_UTF,
                              &out, &len, NULL) == PCRE2_ERROR_UTF8_ERR1 &&
        len == 2 && buf[0] == 0xaa);
  len = sizeof buf;
  CHECK(pcre2_pattern_convert(S("a\x80"), 2,
                              PCRE2_CONVERT_POSIX_EXTENDED | PCRE2_CONVERT_UTF,
                              &out, &len, NULL) == PCRE2_ERROR_UTF8_ERR20 &&
        len == 1);

  /* Syntax errors upstream catches, at the pattern's end. */
  len = SENTINEL;
  CHECK(pcre2_pattern_convert(S("ab\\"), 3, PCRE2_CONVERT_POSIX_BASIC, NULL,
                              &len, NULL) == PCRE2_ERROR_END_BACKSLASH &&
        len == 3);
  len = SENTINEL;
  CHECK(pcre2_pattern_convert(S("a[bc"), 4, PCRE2_CONVERT_POSIX_EXTENDED, NULL,
                              &len, NULL) ==
            PCRE2_ERROR_MISSING_SQUARE_BRACKET &&
        len == 4);

  /* Option words: none, two types, an unknown bit. */
  uint32_t bad[] = {0, PCRE2_CONVERT_UTF,
                    PCRE2_CONVERT_POSIX_BASIC | PCRE2_CONVERT_POSIX_EXTENDED,
                    PCRE2_CONVERT_GLOB | PCRE2_CONVERT_POSIX_BASIC,
                    PCRE2_CONVERT_POSIX_BASIC | 0x100};
  for (size_t i = 0; i < sizeof bad / sizeof bad[0]; i++) {
    out = NULL;
    len = SENTINEL;
    int rc = pcre2_pattern_convert(S("a"), 1, bad[i], &out, &len, NULL);
    if (rc != PCRE2_ERROR_BADOPTION || len != 0 || out != NULL) {
      printf("FAIL options %#x: rc %d len %d\n", (unsigned)bad[i], rc,
             (int)len);
      failures++;
    }
  }
  printf("ok   bad option words\n");

  /* NULL arguments, and (cg-pcre2 only: upstream reads past the end) a length
     no buffer can have. */
  len = SENTINEL;
  CHECK(pcre2_pattern_convert(NULL, 3, PCRE2_CONVERT_POSIX_BASIC, NULL, &len,
                              NULL) == PCRE2_ERROR_NULL &&
        len == 0);
  CHECK(pcre2_pattern_convert(S("a"), 1, PCRE2_CONVERT_POSIX_BASIC, NULL, NULL,
                              NULL) == PCRE2_ERROR_NULL);
#ifndef UPSTREAM
  len = SENTINEL;
  CHECK(pcre2_pattern_convert(S("a"), PCRE2_ZERO_TERMINATED - 1,
                              PCRE2_CONVERT_POSIX_BASIC, NULL, &len,
                              NULL) == PCRE2_ERROR_PATTERN_STRING_TOO_LONG &&
        len == 0);
#endif

  /* Frees of NULL and (cg-pcre2 only) of pointers that are not converted
     patterns. */
  pcre2_converted_pattern_free(NULL);
#ifndef UPSTREAM
  static uint64_t foreign[8];
  pcre2_converted_pattern_free((PCRE2_UCHAR *)&foreign[4]);
  CHECK(foreign[0] == 0 && foreign[4] == 0);
  printf("ok   frees of NULL and foreign pointers ignored\n");
#endif
}

int main(void) {
  caller_buffer();
  length_query();
  allocated();
  refusals();
  return report();
}
