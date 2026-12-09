/* tests/abi/info.c: pcre2_pattern_info through include/pcre2.h (ci/abi.sh).
The name table bytes, which nginx, PHP and GLib walk themselves (design 3.3);
the size of every key's answer, and that exactly that many bytes are
written; the limit keys' PCRE2_ERROR_UNSET; and the refusals (NULL code, a
foreign pointer, unknown keys), which must write nothing. Also cg-pcre2's own
fact accessors (cg-pcre2 additions in pcre2.h): cg_pcre2_pattern_flags and
cg_pcre2_get_leftchar/rightchar. Every check prints a line; the exit status is
the number of failures. */

#define PCRE2_CODE_UNIT_WIDTH 8
#include <pcre2.h>

#include <stdint.h>
#include <stdio.h>
#include <string.h>

#include "check.h"

static pcre2_code *compile(const char *pattern, uint32_t options) {
  int err;
  PCRE2_SIZE off;
  pcre2_code *re = pcre2_compile((PCRE2_SPTR)pattern, PCRE2_ZERO_TERMINATED,
                                 options, &err, &off, NULL);
  if (re == NULL) printf("compile %s failed: %d at %zu\n", pattern, err, off);
  return re;
}

static uint32_t u32_info(const pcre2_code *re, uint32_t what) {
  uint32_t n = 0x5a5a5a5a;
  if (pcre2_pattern_info(re, what, &n) != 0) return 0x5a5a5a5a;
  return n;
}

/* The name table of `pattern` is NAMECOUNT entries of NAMEENTRYSIZE bytes,
   equal to `want` (count * size bytes). */
static int table_is(const char *pattern, uint32_t options, uint32_t count,
                    uint32_t size, const char *want) {
  PCRE2_SPTR table = NULL;
  int ok;
  pcre2_code *re = compile(pattern, options);
  if (re == NULL) return 0;
  ok = u32_info(re, PCRE2_INFO_NAMECOUNT) == count &&
       u32_info(re, PCRE2_INFO_NAMEENTRYSIZE) == size &&
       pcre2_pattern_info(re, PCRE2_INFO_NAMETABLE, &table) == 0 &&
       table != NULL && memcmp(table, want, (size_t)count * size) == 0;
  pcre2_code_free(re);
  return ok;
}

static void name_table(void) {
  /* Entry size 2 + longest name + 1; the group number big-endian, then the
     NUL-padded name. */
  CHECK(table_is("(?<a>.)(?<bcd>.)", 0, 2, 6,
                 "\x00\x01" "a\0\0\0"
                 "\x00\x02" "bcd\0"));
  /* Sorted by name (a prefix first), whatever the group order. */
  CHECK(table_is("(?<zz>a)(?<ab>b)(?<a>c)", 0, 3, 5,
                 "\x00\x03" "a\0\0"
                 "\x00\x02" "ab\0"
                 "\x00\x01" "zz\0"));
  /* Duplicate names stay in pattern order, next to each other. */
  CHECK(table_is("(?<x>a)(?<y>b)(?<x>c)", PCRE2_DUPNAMES, 3, 4,
                 "\x00\x01" "x\0"
                 "\x00\x03" "x\0"
                 "\x00\x02" "y\0"));
  CHECK(table_is("(?J)(?<x>a)(?<x>c)", 0, 2, 4,
                 "\x00\x01" "x\0"
                 "\x00\x02" "x\0"));
  /* No names: count 0, and the pointer is still not NULL. */
  CHECK(table_is("(a)(b)", 0, 0, 0, ""));
}

/* Every key: the NULL-`where` size, and that the answer fills exactly that
   many bytes of the caller's buffer. */
static void key_sizes(void) {
  static const struct {
    uint32_t what;
    size_t size;
  } keys[] = {
      {PCRE2_INFO_ALLOPTIONS, 4},    {PCRE2_INFO_ARGOPTIONS, 4},
      {PCRE2_INFO_BACKREFMAX, 4},    {PCRE2_INFO_BSR, 4},
      {PCRE2_INFO_CAPTURECOUNT, 4},  {PCRE2_INFO_FIRSTCODEUNIT, 4},
      {PCRE2_INFO_FIRSTCODETYPE, 4}, {PCRE2_INFO_FIRSTBITMAP, sizeof(void *)},
      {PCRE2_INFO_HASCRORLF, 4},     {PCRE2_INFO_JCHANGED, 4},
      {PCRE2_INFO_JITSIZE, sizeof(size_t)},
      {PCRE2_INFO_LASTCODEUNIT, 4},  {PCRE2_INFO_LASTCODETYPE, 4},
      {PCRE2_INFO_MATCHEMPTY, 4},    {PCRE2_INFO_MATCHLIMIT, 4},
      {PCRE2_INFO_MAXLOOKBEHIND, 4}, {PCRE2_INFO_MINLENGTH, 4},
      {PCRE2_INFO_NAMECOUNT, 4},     {PCRE2_INFO_NAMEENTRYSIZE, 4},
      {PCRE2_INFO_NAMETABLE, sizeof(PCRE2_SPTR)},
      {PCRE2_INFO_NEWLINE, 4},       {PCRE2_INFO_DEPTHLIMIT, 4},
      {PCRE2_INFO_SIZE, sizeof(size_t)},
      {PCRE2_INFO_HASBACKSLASHC, 4}, {PCRE2_INFO_FRAMESIZE, sizeof(size_t)},
      {PCRE2_INFO_HEAPLIMIT, 4},     {PCRE2_INFO_EXTRAOPTIONS, 4},
  };
  pcre2_code *re = compile("(*LIMIT_MATCH=10)(*LIMIT_DEPTH=20)"
                           "(*LIMIT_HEAP=30)(?<n>a)b", 0);
  size_t i;
  int sizes_ok = 1, writes_ok = 1;
  CHECK(sizeof(keys) / sizeof(keys[0]) == PCRE2_INFO_EXTRAOPTIONS + 1);
  for (i = 0; i < sizeof(keys) / sizeof(keys[0]); i++) {
    unsigned char buf[32];
    size_t j;
    int rc = pcre2_pattern_info(NULL, keys[i].what, NULL);
    if (rc != (int)keys[i].size) {
      printf("key %u: size %d, want %zu\n", keys[i].what, rc, keys[i].size);
      sizes_ok = 0;
    }
    if (re == NULL) continue;
    memset(buf, 0xa5, sizeof buf);
    rc = pcre2_pattern_info(re, keys[i].what, buf + 8);
    for (j = 0; j < sizeof buf; j++) {
      if ((j < 8 || j >= 8 + keys[i].size) && buf[j] != 0xa5) break;
    }
    if (rc != 0 || j != sizeof buf) {
      printf("key %u: rc %d, wrote outside its %zu bytes\n", keys[i].what, rc,
             keys[i].size);
      writes_ok = 0;
    }
  }
  CHECK(sizes_ok);
  CHECK(re != NULL && writes_ok);
  /* The obsolete synonym is the same key. */
  CHECK(PCRE2_INFO_RECURSIONLIMIT == PCRE2_INFO_DEPTHLIMIT);
  CHECK(u32_info(re, PCRE2_INFO_MATCHLIMIT) == 10);
  CHECK(u32_info(re, PCRE2_INFO_DEPTHLIMIT) == 20);
  CHECK(u32_info(re, PCRE2_INFO_HEAPLIMIT) == 30);
  CHECK(u32_info(re, PCRE2_INFO_CAPTURECOUNT) == 1);
  pcre2_code_free(re);
}

static void values(void) {
  uint32_t n;
  pcre2_code *re = compile("(*CRLF)(a)(b)", PCRE2_CASELESS);
  CHECK(re != NULL);
  CHECK(u32_info(re, PCRE2_INFO_CAPTURECOUNT) == 2);
  CHECK(u32_info(re, PCRE2_INFO_NEWLINE) == PCRE2_NEWLINE_CRLF);
  CHECK(u32_info(re, PCRE2_INFO_BSR) == PCRE2_BSR_UNICODE);
  CHECK((u32_info(re, PCRE2_INFO_ARGOPTIONS) & PCRE2_CASELESS) != 0);
  CHECK((u32_info(re, PCRE2_INFO_ALLOPTIONS) & PCRE2_CASELESS) != 0);
  CHECK(u32_info(re, PCRE2_INFO_EXTRAOPTIONS) == 0);
  /* A limit the pattern did not set: UINT32_MAX and PCRE2_ERROR_UNSET. */
  n = 7;
  CHECK(pcre2_pattern_info(re, PCRE2_INFO_MATCHLIMIT, &n) ==
            PCRE2_ERROR_UNSET &&
        n == UINT32_MAX);
  n = 7;
  CHECK(pcre2_pattern_info(re, PCRE2_INFO_DEPTHLIMIT, &n) ==
            PCRE2_ERROR_UNSET &&
        n == UINT32_MAX);
  n = 7;
  CHECK(pcre2_pattern_info(re, PCRE2_INFO_HEAPLIMIT, &n) ==
            PCRE2_ERROR_UNSET &&
        n == UINT32_MAX);
  pcre2_code_free(re);

  re = compile("(*UTF)a", 0);
  CHECK(re != NULL);
  CHECK((u32_info(re, PCRE2_INFO_ALLOPTIONS) & PCRE2_UTF) != 0);
  CHECK((u32_info(re, PCRE2_INFO_ARGOPTIONS) & PCRE2_UTF) == 0);
  pcre2_code_free(re);
}

/* PCRE2_INFO_MINLENGTH as libpcre2 10.49 answers it. A non-capturing group
   holding only a recursion is measured at the level of the branch around it
   (find_minlength()'s once_fudge, #2434), and then a match on a shorter
   subject is not run. */
static void minlength(void) {
  static const struct {
    const char *pattern;
    uint32_t min;
  } rows[] = {
      {"yyy|(?:(?R))\\X", 3},       {"yyy|(?:(?R)){2}\\X", 3},
      {"(yyy|(?:(?1))\\X)", 3},     {"a(yyy|(?:(?1)))b", 5},
      {"yyy|(?:(?R)){2,}\\X", 3},   {"yyy|(?:(?:(?R)))\\X", 1},
      {"yyy|(?:(?R))+\\X", 1},      {"yyy|(?:(?R)){2}+\\X", 1},
      {"yyy|(?:(?R)x)\\X", 2},      {"(a)(?:(?2)){2,}(bc)", 5},
      /* A bounded possessive repeat of a recursion is an OP_ONCE, measured
         in a call of its own, where the recursion marks only its branch
         (#2441). */
      {"yyy|(?R){2}+\\X", 1},       {"yyy|(?R){1}+\\X", 1},
      {"(?:a|(?R){1}+)b", 1},       {"yyy|(?R){2}\\X", 3},
      {"a(?R){2}+b|c", 1},          {"yyy|(?R){2,3}+\\X", 1},
      {"(yyy|(?1){1}+\\X)", 1},     {"a(yyy|(?1){2}+)b", 2},
      {"yyy|(?R){2,}+\\X", 3},      {"(abc)(?1){2,5}+", 9},
      /* Copies of a lookbehind or negative lookahead ({n}, not possessive)
         are skipped as one is, so the lookahead's 'a' is an asserted first
         code unit, which counts one (#2486). */
      {"(?<=b){1}(?=a)", 1},        {"(?!b){3}(?=a)", 1},
      {"(?<=b){1}(*pla:abc)", 2},   {"(?<=b){1,2}(?=a)", 0},
  };
  size_t i;
  for (i = 0; i < sizeof(rows) / sizeof(rows[0]); i++) {
    pcre2_code *re = compile(rows[i].pattern, 0);
    uint32_t n = re == NULL ? 0x5a5a5a5a : u32_info(re, PCRE2_INFO_MINLENGTH);
    if (n != rows[i].min)
      printf("%s: MINLENGTH %u, want %u\n", rows[i].pattern, n, rows[i].min);
    CHECK(n == rows[i].min);
    pcre2_code_free(re);
  }
  /* (a?)* is an S bracket, measured 0 without a call, so each (?1){1}+ of
     it is one call, its OP_ONCE's: 1000 fit in find_minlength()'s call
     limit and 1001 do not (#2441). */
  {
    static const struct {
      int copies;
      uint32_t min;
    } limit[] = {{1000, 3}, {1001, 1}};
    static char p[8192];
    for (i = 0; i < sizeof(limit) / sizeof(limit[0]); i++) {
      size_t len = 0;
      int k;
      memcpy(p, "(a?)*", 5);
      len = 5;
      for (k = 0; k < limit[i].copies; k++, len += 8)
        memcpy(p + len, "(?1){1}+", 8);
      memcpy(p + len, "xyz", 4);
      {
        pcre2_code *re = compile(p, 0);
        uint32_t n =
            re == NULL ? 0x5a5a5a5a : u32_info(re, PCRE2_INFO_MINLENGTH);
        if (n != limit[i].min)
          printf("(a?)* (?1){1}+ x %d: MINLENGTH %u, want %u\n",
                 limit[i].copies, n, limit[i].min);
        CHECK(n == limit[i].min);
        pcre2_code_free(re);
      }
    }
  }
  {
    pcre2_code *re = compile("yyy|(?:(?R))\\X", 0);
    pcre2_match_data *md = pcre2_match_data_create(1, NULL);
    CHECK(re != NULL && md != NULL &&
          pcre2_match(re, (PCRE2_SPTR) "x", 1, 0, 0, md, NULL) ==
              PCRE2_ERROR_NOMATCH);
    pcre2_match_data_free(md);
    pcre2_code_free(re);
  }
}

/* PCRE2_INFO_FIRSTBITMAP as libpcre2 10.49 answers it. A negative lookahead
   whose body only changes an option is a real assertion, which the start
   bitmap skips; one whose body changes nothing is (*FAIL), which has none
   (#2487). `has`: a bitmap whose bytes 6 and 7 are '0' to '9's 0xff and
   0x03; otherwise NULL. */
static void first_bitmap(void) {
  static const struct {
    const char *pattern;
    int has;
  } rows[] = {
      {"(?!(?i))\\d", 1}, {"(?!(?s))\\d", 1},       {"(?!(?i)(?s))\\d", 1},
      {"(?!)\\d", 0},     {"(?i)(?!(?i))\\d", 0},   {"(?!(?#c))\\d", 0},
  };
  size_t i;
  for (i = 0; i < sizeof(rows) / sizeof(rows[0]); i++) {
    const uint8_t *map = (const uint8_t *)1;
    pcre2_code *re = compile(rows[i].pattern, 0);
    int ok = re != NULL &&
             pcre2_pattern_info(re, PCRE2_INFO_FIRSTBITMAP, &map) == 0 &&
             (rows[i].has ? map != NULL && map[6] == 0xff && map[7] == 0x03
                          : map == NULL);
    if (!ok) printf("%s: FIRSTBITMAP differs\n", rows[i].pattern);
    CHECK(ok);
    pcre2_code_free(re);
  }
}

/* Negative: each refusal returns upstream's code and writes nothing. */
static void refusals(void) {
  uint32_t n = 7;
  PCRE2_SPTR p = (PCRE2_SPTR) "x";
  pcre2_code *re = compile("a", 0);
  pcre2_compile_context *cc = pcre2_compile_context_create(NULL);

  CHECK(pcre2_pattern_info(NULL, PCRE2_INFO_CAPTURECOUNT, &n) ==
        PCRE2_ERROR_NULL);
  CHECK(pcre2_pattern_info(NULL, PCRE2_INFO_NAMETABLE, &p) ==
        PCRE2_ERROR_NULL);
  /* An unknown key with NULL `where` is not a size query. */
  CHECK(pcre2_pattern_info(NULL, 27, NULL) == PCRE2_ERROR_NULL);
  CHECK(pcre2_pattern_info(re, 27, NULL) == PCRE2_ERROR_BADOPTION);
  CHECK(pcre2_pattern_info(re, 27, &n) == PCRE2_ERROR_BADOPTION);
  CHECK(pcre2_pattern_info(re, 0xffffffffu, &n) == PCRE2_ERROR_BADOPTION);
  /* A live object of another type is not a code object. */
  CHECK(cc != NULL &&
        pcre2_pattern_info((const pcre2_code *)cc, PCRE2_INFO_CAPTURECOUNT,
                           &n) == PCRE2_ERROR_BADMAGIC);
  CHECK(n == 7 && strcmp((const char *)p, "x") == 0);
  pcre2_compile_context_free(cc);
  pcre2_code_free(re);
}

static void cg_pcre2_facts(void) {
  uint32_t f = 0x5a5a5a5a;
  pcre2_code *re = compile("(?i)ab(?-i)c", 0);
  pcre2_code *plain = compile("abc", 0);
  pcre2_code *look = compile("(?<=a)b(?=cd)", 0);
  pcre2_match_data *md = pcre2_match_data_create(4, NULL);
  pcre2_compile_context *cc = pcre2_compile_context_create(NULL);
  CHECK(cg_pcre2_pattern_flags(re, &f) == 0 && f == CG_PCRE2_FIRSTCASELESS);
  CHECK(cg_pcre2_pattern_flags(plain, &f) == 0 && f == 0);
  /* The text a match inspected: the lookbehind reads 'a', the lookahead
     "cd". A failed match resets the bounds. */
  CHECK(pcre2_match(look, (PCRE2_SPTR) "xabcde", 6, 0, 0, md, NULL) == 1);
  CHECK(pcre2_get_ovector_pointer(md)[0] == 2);
  CHECK(cg_pcre2_get_leftchar(md) == 1 && cg_pcre2_get_rightchar(md) == 5);
  CHECK(pcre2_match(look, (PCRE2_SPTR) "xab", 3, 0, 0, md, NULL) ==
        PCRE2_ERROR_NOMATCH);
  CHECK(cg_pcre2_get_leftchar(md) == 0 && cg_pcre2_get_rightchar(md) == 0);
  /* Negative: NULL and foreign pointers are refused without writing. */
  f = 7;
  CHECK(cg_pcre2_pattern_flags(NULL, &f) == PCRE2_ERROR_NULL);
  CHECK(cg_pcre2_pattern_flags(re, NULL) == PCRE2_ERROR_NULL);
  CHECK(cc != NULL &&
        cg_pcre2_pattern_flags((const pcre2_code *)cc, &f) == PCRE2_ERROR_BADMAGIC);
  CHECK(f == 7);
  CHECK(cg_pcre2_get_leftchar(NULL) == 0 && cg_pcre2_get_rightchar(NULL) == 0);
  CHECK(cg_pcre2_get_leftchar((pcre2_match_data *)cc) == 0);
  pcre2_compile_context_free(cc);
  pcre2_match_data_free(md);
  pcre2_code_free(look);
  pcre2_code_free(plain);
  pcre2_code_free(re);
}

int main(void) {
  name_table();
  key_sizes();
  values();
  minlength();
  first_bitmap();
  refusals();
  cg_pcre2_facts();
  return report();
}
