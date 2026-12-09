/* tests/abi/wide/wide.c: libpcre2-16 and libpcre2-32 through include/pcre2.h
(ci/abi.sh, design 5.1).

ci/abi.sh compiles this file twice, with -DPCRE2_CODE_UNIT_WIDTH=16 linked
against -lpcre2-16 and with =32 against -lpcre2-32, and uses only the
generic names, as a program written for one width does. It checks
pcre2_config, compile and match (UTF and code units above 0xff), the name
table in the width's layout, substring extraction, substitute, a numbered
and a string callout, cg-pcre2's own accessors, and cg_pcre2_serialize_decode_n.
Every check prints a line;
the exit status is the number of failures. */

#ifndef PCRE2_CODE_UNIT_WIDTH
#error "build with -DPCRE2_CODE_UNIT_WIDTH=16 or 32"
#endif
#include <pcre2.h>

#include <stddef.h>
#include <stdint.h>
#include <stdio.h>
#include <string.h>

#if PCRE2_CODE_UNIT_WIDTH != 16 && PCRE2_CODE_UNIT_WIDTH != 32
#error "this test is for the 16- and 32-bit libraries"
#endif

static int failures;

#define CHECK(cond)                                                    \
  do {                                                                 \
    if (cond) {                                                        \
      printf("ok   %d: %s\n", PCRE2_CODE_UNIT_WIDTH, #cond);           \
    } else {                                                           \
      printf("FAIL %d: %s (%s:%d)\n", PCRE2_CODE_UNIT_WIDTH, #cond,    \
             __FILE__, __LINE__);                                      \
      failures++;                                                      \
    }                                                                  \
  } while (0)

/* ASCII text as units of the width, in one of a few static buffers. */
static PCRE2_SPTR S(const char *s) {
  static PCRE2_UCHAR bufs[4][128];
  static int next;
  PCRE2_UCHAR *b = bufs[next++ % 4];
  size_t i = 0;
  for (; s[i] != 0 && i < 127; i++) b[i] = (PCRE2_UCHAR)(unsigned char)s[i];
  b[i] = 0;
  return b;
}

/* The units u[0..n) are the ASCII text s, and u[n] is the terminator. */
static int eq(PCRE2_SPTR u, size_t n, const char *s) {
  if (strlen(s) != n) return 0;
  for (size_t i = 0; i < n; i++)
    if (u[i] != (PCRE2_UCHAR)(unsigned char)s[i]) return 0;
  return u[n] == 0;
}

static void config(void) {
  uint32_t n = 0;
  CHECK(pcre2_config(PCRE2_CONFIG_COMPILED_WIDTHS, &n) == 0 && n == 7);
  CHECK(pcre2_config(PCRE2_CONFIG_EFFECTIVE_LINKSIZE, &n) == 0 &&
        n == (PCRE2_CODE_UNIT_WIDTH == 32 ? 4u : 2u));
  /* The version text is written in units of the width. */
  PCRE2_UCHAR buf[128];
  int len = pcre2_config(PCRE2_CONFIG_VERSION, NULL);
  CHECK(len > 0 && len <= (int)(sizeof buf / sizeof buf[0]));
  CHECK(pcre2_config(PCRE2_CONFIG_VERSION, buf) == len);
  CHECK(buf[len - 1] == 0);
  char ascii[128];
  for (int i = 0; i < len; i++) ascii[i] = (char)buf[i];
  ascii[len - 1] = 0;
  printf("     version: %s\n", ascii);
  /* #2204: manuals through 10.47 let a caller pass 24 code units. */
  CHECK(len <= 24 && strcmp(ascii, "10.49 2026-09-28 (cg)") == 0);
  /* Negative: unknown key. */
  n = 7;
  CHECK(pcre2_config(9999, &n) == PCRE2_ERROR_BADOPTION && n == 7);
}

static pcre2_code *compile(const char *pattern, uint32_t options) {
  int err = 0;
  PCRE2_SIZE off = 0;
  return pcre2_compile(S(pattern), PCRE2_ZERO_TERMINATED, options, &err, &off,
                       NULL);
}

static void match(void) {
  pcre2_code *re = compile("(?<first>a+)(?<second>b)", 0);
  CHECK(re != NULL);
  pcre2_match_data *md = pcre2_match_data_create_from_pattern(re, NULL);
  CHECK(md != NULL && pcre2_get_ovector_count(md) == 3);
  CHECK(pcre2_match(re, S("xaab"), 4, 0, 0, md, NULL) == 3);
  PCRE2_SIZE *ov = pcre2_get_ovector_pointer(md);
  CHECK(ov[0] == 1 && ov[1] == 4 && ov[2] == 1 && ov[3] == 3 && ov[4] == 3 &&
        ov[5] == 4);
  CHECK(pcre2_match(re, S("xyz"), 3, 0, 0, md, NULL) == PCRE2_ERROR_NOMATCH);

  /* The name table: the group number in the first unit, then the name,
     zero-padded to the entry size. */
  uint32_t count = 0, size = 0;
  PCRE2_SPTR table = NULL;
  CHECK(pcre2_pattern_info(re, PCRE2_INFO_NAMECOUNT, &count) == 0 &&
        count == 2);
  CHECK(pcre2_pattern_info(re, PCRE2_INFO_NAMEENTRYSIZE, &size) == 0 &&
        size == 8);
  CHECK(pcre2_pattern_info(re, PCRE2_INFO_NAMETABLE, &table) == 0 &&
        table != NULL);
  if (table != NULL && size == 8) {
    CHECK(table[0] == 1 && eq(table + 1, 5, "first"));
    CHECK(table[8] == 2 && eq(table + 9, 6, "second"));
  }
  CHECK(pcre2_substring_number_from_name(re, S("second")) == 2);
  CHECK(pcre2_substring_number_from_name(re, S("third")) ==
        PCRE2_ERROR_NOSUBSTRING);

  /* Substrings by name and number, in units. */
  CHECK(pcre2_match(re, S("xaab"), 4, 0, 0, md, NULL) == 3);
  PCRE2_UCHAR *got = NULL;
  PCRE2_SIZE len = 0;
  CHECK(pcre2_substring_get_byname(md, S("first"), &got, &len) == 0 &&
        eq(got, len, "aa"));
  pcre2_substring_free(got);
  PCRE2_UCHAR buf[8];
  len = sizeof buf / sizeof buf[0];
  CHECK(pcre2_substring_copy_bynumber(md, 2, buf, &len) == 0 &&
        eq(buf, len, "b"));
  /* Negative: one unit too short for "aa" and its terminator. */
  len = 2;
  CHECK(pcre2_substring_copy_bynumber(md, 1, buf, &len) ==
        PCRE2_ERROR_NOMEMORY);
  pcre2_match_data_free(md);
  pcre2_code_free(re);

  /* Code units above 0xff, and in UTF mode a character outside the BMP:
     two units at 16 bits, one at 32. Offsets are in code units. */
  re = compile("\\x{100}+", 0);
  md = pcre2_match_data_create(1, NULL);
  PCRE2_UCHAR wide[] = {0x41, 0x100, 0x100, 0x42, 0};
  CHECK(re != NULL && pcre2_match(re, wide, 4, 0, 0, md, NULL) == 1);
  ov = pcre2_get_ovector_pointer(md);
  CHECK(ov[0] == 1 && ov[1] == 3);
  pcre2_code_free(re);
  re = compile("^.b", PCRE2_UTF);
  CHECK(re != NULL);
#if PCRE2_CODE_UNIT_WIDTH == 16
  PCRE2_UCHAR face[] = {0xd83d, 0xde00, 0x62, 0};
  PCRE2_SIZE facelen = 3;
  /* Negative: a lone surrogate is invalid UTF-16. */
  PCRE2_UCHAR bad[] = {0xd83d, 0x62, 0};
  CHECK(pcre2_match(re, bad, 2, 0, 0, md, NULL) == PCRE2_ERROR_UTF16_ERR2);
#else
  PCRE2_UCHAR face[] = {0x1f600, 0x62, 0};
  PCRE2_SIZE facelen = 2;
  /* Negative: a surrogate is not a character in UTF-32. */
  PCRE2_UCHAR bad[] = {0xd83d, 0x62, 0};
  CHECK(pcre2_match(re, bad, 2, 0, 0, md, NULL) == PCRE2_ERROR_UTF32_ERR1);
#endif
  CHECK(pcre2_match(re, face, facelen, 0, 0, md, NULL) == 1);
  ov = pcre2_get_ovector_pointer(md);
  CHECK(ov[0] == 0 && ov[1] == facelen);
  pcre2_match_data_free(md);
  pcre2_code_free(re);
}

static void substitute(void) {
  pcre2_code *re = compile("(\\w+) (\\w+)", 0);
  CHECK(re != NULL);
  PCRE2_UCHAR out[64];
  PCRE2_SIZE len = sizeof out / sizeof out[0];
  int rc = pcre2_substitute(re, S("hello world, big cat"), PCRE2_ZERO_TERMINATED,
                            0, PCRE2_SUBSTITUTE_GLOBAL, NULL, NULL,
                            S("$2-${1}"), PCRE2_ZERO_TERMINATED, out, &len);
  CHECK(rc == 2 && eq(out, len, "world-hello, cat-big"));
  /* Negative: too small, with the length it needs reported in units. */
  len = 4;
  rc = pcre2_substitute(re, S("hello world"), PCRE2_ZERO_TERMINATED, 0,
                        PCRE2_SUBSTITUTE_OVERFLOW_LENGTH, NULL, NULL,
                        S("$2-$1"), PCRE2_ZERO_TERMINATED, out, &len);
  CHECK(rc == PCRE2_ERROR_NOMEMORY && len == 12);
  pcre2_code_free(re);
}

struct seen {
  int calls;
  uint32_t numbers[4];
  PCRE2_SIZE positions[4];
  int string_ok;
};

static int callout(pcre2_callout_block *b, void *data) {
  struct seen *s = data;
  if (s->calls < 4) {
    s->numbers[s->calls] = b->callout_number;
    s->positions[s->calls] = b->current_position;
  }
  if (b->callout_string != NULL)
    s->string_ok = eq(b->callout_string, b->callout_string_length, "tag");
  s->calls++;
  return 0;
}

static void callouts(void) {
  pcre2_code *re = compile("a(?C7)b(?C'tag')c", 0);
  CHECK(re != NULL);
  pcre2_match_context *mc = pcre2_match_context_create(NULL);
  struct seen s;
  memset(&s, 0, sizeof s);
  CHECK(pcre2_set_callout(mc, callout, &s) == 0);
  pcre2_match_data *md = pcre2_match_data_create(1, NULL);
  CHECK(pcre2_match(re, S("xabc"), 4, 0, 0, md, mc) == 1);
  CHECK(s.calls == 2);
  CHECK(s.numbers[0] == 7 && s.positions[0] == 2);
  CHECK(s.numbers[1] == 0 && s.positions[1] == 3 && s.string_ok);
  pcre2_match_data_free(md);
  pcre2_match_context_free(mc);
  pcre2_code_free(re);
}

/* cg-pcre2's own accessors, by their generic names. */
static void accessors(void) {
  uint32_t flags = 99;
  pcre2_code *re = compile("(?i)ab(?-i)c", 0);
  CHECK(re != NULL);
  CHECK(cg_pcre2_pattern_flags(re, &flags) == 0 &&
        flags == CG_PCRE2_FIRSTCASELESS);
  /* The text a match inspected: the lookbehind reads 'a', the lookahead
     "cd". */
  pcre2_code *look = compile("(?<=a)b(?=cd)", 0);
  pcre2_match_data *md = pcre2_match_data_create(1, NULL);
  CHECK(pcre2_match(look, S("xabcde"), 6, 0, 0, md, NULL) == 1);
  CHECK(cg_pcre2_get_leftchar(md) == 1 && cg_pcre2_get_rightchar(md) == 5);
  /* Negative: NULLs. */
  CHECK(cg_pcre2_pattern_flags(NULL, &flags) == PCRE2_ERROR_NULL);
  CHECK(cg_pcre2_get_leftchar(NULL) == 0);
  pcre2_match_data_free(md);
  pcre2_code_free(look);
  pcre2_code_free(re);
}

/* cg_pcre2_serialize_decode_n (ABI-035) at this width: a stream from
pcre2_serialize_encode decodes from its own length and from a longer
buffer, and matches as the original does. */
static void serialized(void) {
  pcre2_code *re = compile("a(b+)c", 0);
  const pcre2_code *list[1] = {re};
  pcre2_code *out[1] = {NULL};
  uint8_t *bytes = NULL;
  uint8_t longer[512];
  PCRE2_SIZE size = 0;
  CHECK(re != NULL);
  CHECK(pcre2_serialize_encode(list, 1, &bytes, &size, NULL) == 1);
  CHECK(size + 8 <= sizeof longer);
  CHECK(cg_pcre2_serialize_decode_n(out, 1, bytes, size, NULL) == 1);
  if (out[0] != NULL) {
    pcre2_match_data *md = pcre2_match_data_create(2, NULL);
    CHECK(pcre2_match(out[0], S("xabbc"), 5, 0, 0, md, NULL) == 2);
    pcre2_match_data_free(md);
    pcre2_code_free(out[0]);
    out[0] = NULL;
  }
  if (size + 8 <= sizeof longer) {
    memcpy(longer, bytes, size);
    memset(longer + size, 'x', 8);
    CHECK(cg_pcre2_serialize_decode_n(out, 1, longer, size + 8, NULL) == 1);
    pcre2_code_free(out[0]);
    out[0] = NULL;
  }
  /* Negative: a length one short of what the header declares. */
  CHECK(cg_pcre2_serialize_decode_n(out, 1, bytes, size - 1, NULL) ==
        PCRE2_ERROR_BADSERIALIZEDDATA);
  CHECK(out[0] == NULL);
  pcre2_serialize_free(bytes);
  pcre2_code_free(re);
}

int main(void) {
  config();
  match();
  substitute();
  callouts();
  accessors();
  serialized();
  printf("%s (%d-bit): %d failure(s)\n", failures ? "FAIL" : "PASS",
         PCRE2_CODE_UNIT_WIDTH, failures);
  return failures;
}
