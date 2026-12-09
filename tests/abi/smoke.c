/* tests/abi/smoke.c: the C ABI smoke test (ci/abi.sh). Compiled against
include/pcre2.h with the generic names (PCRE2_CODE_UNIT_WIDTH 8) and linked
against target/<profile>/libpcre2-8.so; checks the basic exports and the
convert API, including glob conversion. Every check prints a line; the exit
status is the number of failures. */

#define PCRE2_CODE_UNIT_WIDTH 8
#include <pcre2.h>

#include <errno.h>
#include <stdio.h>
#include <string.h>

#include "check.h"

static void config(void) {
  char buf[128];
  uint32_t n = 0;
  int len = pcre2_config(PCRE2_CONFIG_VERSION, NULL);
  CHECK(len > 0 && len <= (int)sizeof buf);
  CHECK(pcre2_config(PCRE2_CONFIG_VERSION, buf) == len);
  printf("     version: %s\n", buf);
  /* #2204: manuals through 10.47 let a caller pass 24 code units. */
  CHECK(len <= 24 && strcmp(buf, "10.49 2026-09-28 (cg)") == 0);
  CHECK(pcre2_config(PCRE2_CONFIG_JIT, &n) == 0 && n == 1);
  CHECK(pcre2_config(PCRE2_CONFIG_UNICODE, &n) == 0 && n == 1);
  CHECK(pcre2_config(PCRE2_CONFIG_UNICODE_VERSION, buf) > 0 &&
        strcmp(buf, "17.0.0") == 0);
  CHECK(pcre2_config(PCRE2_CONFIG_JITTARGET, buf) > 0 &&
        strcmp(buf, CG_PCRE2_JITTARGET) == 0);
  CHECK(pcre2_config(PCRE2_CONFIG_NEWLINE, &n) == 0 && n == PCRE2_NEWLINE_LF);
  CHECK(pcre2_config(PCRE2_CONFIG_MATCHLIMIT, NULL) == sizeof(uint32_t));
  /* Negative: unknown key. */
  n = 7;
  CHECK(pcre2_config(9999, &n) == PCRE2_ERROR_BADOPTION && n == 7);
  printf("     cg_pcre2_version: %s\n", cg_pcre2_version());
  CHECK(strlen(cg_pcre2_version()) > 0);
}

static void messages(void) {
  PCRE2_UCHAR buf[256];
  CHECK(pcre2_get_error_message(PCRE2_ERROR_NOMATCH, buf, sizeof buf) == 8 &&
        strcmp((char *)buf, "no match") == 0);
  CHECK(pcre2_get_error_message(PCRE2_ERROR_MISSING_CLOSING_PARENTHESIS, buf,
                                sizeof buf) > 0 &&
        strcmp((char *)buf, "missing closing parenthesis") == 0);
  /* Negative: truncation is terminated and reports NOMEMORY; a non-code is
     BADDATA. */
  CHECK(pcre2_get_error_message(PCRE2_ERROR_NOMATCH, buf, 4) ==
            PCRE2_ERROR_NOMEMORY &&
        strcmp((char *)buf, "no ") == 0);
  CHECK(pcre2_get_error_message(50, buf, sizeof buf) == PCRE2_ERROR_BADDATA);
  /* 0 is not an error code either, as in libpcre2 10.49. */
  CHECK(pcre2_get_error_message(0, buf, sizeof buf) == PCRE2_ERROR_BADDATA);
}

static void compile_and_match(void) {
  int err = 0;
  PCRE2_SIZE off = 1;
  PCRE2_UCHAR msg[256];
  pcre2_code *re = pcre2_compile((PCRE2_SPTR) "a+b", PCRE2_ZERO_TERMINATED, 0,
                                 &err, &off, NULL);
  CHECK(re != NULL);
  CHECK(err == 100 && off == 0);
  CHECK(pcre2_get_error_message(err, msg, sizeof msg) > 0 &&
        strcmp((char *)msg, "no error") == 0);
  printf("     compile: %d %s\n", err, msg);
  pcre2_match_data *found = pcre2_match_data_create_from_pattern(re, NULL);
  CHECK(found != NULL &&
        pcre2_match(re, (PCRE2_SPTR) "xaab", 4, 0, 0, found, NULL) == 1 &&
        pcre2_get_ovector_pointer(found)[0] == 1);
  pcre2_match_data_free(found);
  pcre2_code_free(re);
  pcre2_code_free(NULL); /* NULL is fine */

  /* Negative: upstream's NULL argument rules. */
  CHECK(pcre2_compile(NULL, 3, 0, &err, &off, NULL) == NULL &&
        err == PCRE2_ERROR_NULL_PATTERN);
  CHECK(pcre2_compile((PCRE2_SPTR) "a", 1, 0, &err, NULL, NULL) == NULL &&
        err == PCRE2_ERROR_NULL_ERROROFFSET);

  pcre2_match_data *md = pcre2_match_data_create(4, NULL);
  CHECK(md != NULL);
  CHECK(pcre2_get_ovector_count(md) == 4);
  PCRE2_SIZE *ov = pcre2_get_ovector_pointer(md);
  CHECK(ov != NULL && ov[0] == PCRE2_UNSET && ov[7] == PCRE2_UNSET);
  CHECK(pcre2_match(NULL, (PCRE2_SPTR) "ab", 2, 0, 0, md, NULL) ==
        PCRE2_ERROR_NULL);
  CHECK(pcre2_match_data_create_from_pattern(NULL, NULL) == NULL);
  pcre2_match_data_free(md);
  pcre2_match_data_free(NULL);
}

/* The exports that were stubs until #53: the convert context is real, and
   pcre2_pattern_convert converts globs with its separator and escape (POSIX
   conversion is tested in convert.c). */
static void convert(void) {
  pcre2_convert_context *cc = pcre2_convert_context_create(NULL);
  CHECK(cc != NULL);
  CHECK(pcre2_set_glob_separator(cc, '.') == 0);
  CHECK(pcre2_set_glob_escape(cc, '`') == 0);
  CHECK(pcre2_set_glob_escape(cc, 0) == 0);
  pcre2_convert_context *copy = pcre2_convert_context_copy(cc);
  CHECK(copy != NULL && copy != cc);
  pcre2_convert_context_free(copy);

  /* Separator '.', no escape: the backslash is a literal. */
  PCRE2_UCHAR buf[40];
  PCRE2_UCHAR *out = buf;
  PCRE2_SIZE len = sizeof buf;
  memset(buf, 0xaa, sizeof buf);
  CHECK(pcre2_pattern_convert((PCRE2_SPTR) "*.c\\", 4, PCRE2_CONVERT_GLOB,
                              &out, &len, cc) == 0 &&
        out == buf && len == 20 &&
        memcmp(buf, "(?s)\\A[^\\.]*?\\.c\\\\\\z", 21) == 0 &&
        buf[21] == 0xaa);
  /* Negative: one unit short is NOMEMORY at the pattern's end, and nothing
     past *blength is written. */
  memset(buf, 0xaa, sizeof buf);
  len = 20;
  CHECK(pcre2_pattern_convert((PCRE2_SPTR) "*.c\\", 4, PCRE2_CONVERT_GLOB,
                              &out, &len, cc) == PCRE2_ERROR_NOMEMORY &&
        len == 4 && buf[20] == 0xaa);
  /* Negative: an unterminated bracket, at the offset upstream reports. */
  len = 77;
  CHECK(pcre2_pattern_convert((PCRE2_SPTR) "a[bc", 4, PCRE2_CONVERT_GLOB, NULL,
                              &len, cc) == PCRE2_ERROR_MISSING_SQUARE_BRACKET &&
        len == 4);
  len = 77;
  CHECK(pcre2_pattern_convert((PCRE2_SPTR) "a.b", PCRE2_ZERO_TERMINATED,
                              PCRE2_CONVERT_POSIX_EXTENDED, NULL, &len,
                              NULL) == 0 &&
        len == 9);
  pcre2_converted_pattern_free(NULL);

  /* Negative: values upstream refuses, NULL arguments, NULL frees. */
  CHECK(pcre2_set_glob_separator(cc, 'a') == PCRE2_ERROR_BADDATA);
  CHECK(pcre2_set_glob_escape(cc, 'a') == PCRE2_ERROR_BADDATA);
  CHECK(pcre2_set_glob_escape(cc, 0x15c) == PCRE2_ERROR_BADDATA);
  CHECK(pcre2_set_glob_separator(NULL, '/') == PCRE2_ERROR_NULL);
  CHECK(pcre2_set_glob_escape(NULL, 0) == PCRE2_ERROR_NULL);
  CHECK(pcre2_convert_context_copy(NULL) == NULL);
  len = 77;
  CHECK(pcre2_pattern_convert(NULL, 3, PCRE2_CONVERT_GLOB, &out, &len, NULL) ==
            PCRE2_ERROR_NULL &&
        len == 0);
  CHECK(pcre2_pattern_convert((PCRE2_SPTR) "a", 1, PCRE2_CONVERT_GLOB, &out,
                              NULL, NULL) == PCRE2_ERROR_NULL);
  pcre2_convert_context_free(cc);
  pcre2_convert_context_free(NULL);
}

int main(void) {
  /* Loading the library leaves errno as the loader found it: 0 at the start
     of main, as with Wolfi's libpcre2. Read first, before any call can set
     it (#1179). */
  int errno_at_main = errno;
  CHECK(errno_at_main == 0);
  config();
  messages();
  compile_and_match();
  convert();
  return report();
}
