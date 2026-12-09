/* tests/abi/maketables.c: pcre2_maketables and pcre2_maketables_free
through include/pcre2.h (ci/abi.sh, which runs from the repository root).

1. In the C locale the block equals upstream's pcre2_chartables.c.dist
   (crates/cg-pcre2/tests/fixtures) byte for byte.
2. In every locale this test can select, the block equals a reference
   built here with upstream's pcre2_maketables.c algorithm over the C
   library's <ctype.h>. If no installed locale changes any byte from the C
   locale's block, a SKIP line says so, or a FAIL line when
   CG_PCRE2_EXPECT_LATIN1_LOCALE is set (the dev and CI images set it and
   install glibc-locale-en).
3. A general context's allocator serves the block and gets it back; a
   failing allocator gives NULL.
4. A free given a general context without the magic word frees nothing
   and calls no allocator (ABI-037).
5. Under a block where 0xff has another case (0xbe, as ISO 8859-15's
   Ÿ), a caseless 0xff first or last code unit matches the other case on
   every call and every compile, whatever ran before (ABI-039, #967).
6. Under a block whose case flip is not its own inverse (el_GR's sigmas),
   caseless characters match as libpcre2 10.49's matcher has them
   (ABI-041, #947).

Every check prints a line; the exit status is the number of failures. */

#define PCRE2_CODE_UNIT_WIDTH 8
#include <pcre2.h>

#include <ctype.h>
#include <locale.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

#define TABLES_LENGTH 1088
#define FIXTURE "crates/cg-pcre2/tests/fixtures/pcre2_chartables.c.dist"

#include "check.h"

/* The byte values of PRIV(default_tables)[] in the fixture: the numbers
between the first '{' and the closing "};", comments skipped. Returns the
count, or -1 if the file cannot be read or holds too many. */
static int read_fixture(uint8_t *out, int max) {
  FILE *f = fopen(FIXTURE, "r");
  static char buf[64 * 1024];
  size_t len;
  char *p, *end;
  int n = 0;
  if (f == NULL) return -1;
  len = fread(buf, 1, sizeof(buf) - 1, f);
  fclose(f);
  buf[len] = 0;
  p = strstr(buf, "default_tables)[] = {");
  if (p == NULL) return -1;
  p = strchr(p, '{') + 1;
  end = strstr(p, "};");
  if (end == NULL) return -1;
  while (p < end) {
    if (p[0] == '/' && p[1] == '*') {
      char *c = strstr(p + 2, "*/");
      if (c == NULL) return -1;
      p = c + 2;
    } else if (*p >= '0' && *p <= '9') {
      unsigned long v = strtoul(p, &p, 0);
      if (n >= max || v > 255) return -1;
      out[n++] = (uint8_t)v;
    } else {
      p++;
    }
  }
  return n;
}

/* Upstream's pcre2_maketables.c, over this process's <ctype.h>: the
   lower-case and case-flip loops transcribe src/pcre2_maketables.c at tag
   pcre2-10.49 (PCRE2Project/pcre2), lines 99-103 and 107-112, without the
   EBCDIC charfn_to/charfn_from mapping (the identity here). Both keep the
   byte itself when the answer is 256 or more:

     for (i = 0; i < 256; i++)
       {
       int c = charfn_from(tolower(charfn_to(i)));
       *p++ = (c < 256)? c : i;
       }

   10.44 to 10.46 had the unguarded `*p++ = tolower(i);` for lcc; the guard
   came in 10.47 with ChangeLog item 6 (#656, #695, z/OS and EBCDIC). */
static void reference(uint8_t *t) {
  uint8_t *p = t;
  int i;
  for (i = 0; i < 256; i++) {
    int c = tolower(i);
    *p++ = (uint8_t)((c < 256) ? c : i);
  }
  for (i = 0; i < 256; i++) {
    int c = islower(i) ? toupper(i) : tolower(i);
    *p++ = (uint8_t)((c < 256) ? c : i);
  }
  memset(p, 0, 320);
  for (i = 0; i < 256; i++) {
    uint8_t bit = (uint8_t)(1u << (i & 7));
    if (isdigit(i)) p[64 + i / 8] |= bit;
    if (isupper(i)) p[96 + i / 8] |= bit;
    if (islower(i)) p[128 + i / 8] |= bit;
    if (isalnum(i)) p[160 + i / 8] |= bit;
    if (i == '_') p[160 + i / 8] |= bit;
    if (isspace(i)) p[0 + i / 8] |= bit;
    if (isxdigit(i)) p[32 + i / 8] |= bit;
    if (isgraph(i)) p[192 + i / 8] |= bit;
    if (isprint(i)) p[224 + i / 8] |= bit;
    if (ispunct(i)) p[256 + i / 8] |= bit;
    if (iscntrl(i)) p[288 + i / 8] |= bit;
  }
  p += 320;
  for (i = 0; i < 256; i++) {
    int x = 0;
    if (isspace(i)) x += 0x01;
    if (isalpha(i)) x += 0x02;
    if (islower(i)) x += 0x04;
    if (isdigit(i)) x += 0x08;
    if (isalnum(i) || i == '_') x += 0x10;
    *p++ = (uint8_t)x;
  }
}

struct counts {
  int mallocs;
  int frees;
  int fail;
};

static struct counts counts;

static void *count_malloc(size_t size, void *data) {
  struct counts *c = data;
  if (c->fail) return NULL;
  c->mallocs++;
  return malloc(size);
}

static void count_free(void *block, void *data) {
  struct counts *c = data;
  if (block != NULL) c->frees++;
  free(block);
}

/* 5. `c_tables` with 0xff and 0xbe each other's case in fcc (the second
block of 256), and 0xbe's lower case 0xff in lcc. Each pattern is compiled three times with another compile
between, and each code is matched 200 times, past the calls that profile
its required code unit. Every call must match: the answer may not depend
on how many calls a code, or an identical earlier compile, has seen. */
static void caseless_ff(const uint8_t *c_tables) {
  static const struct {
    const char *pattern, *subject;
  } cases[] = {
      {"(?i)^\\xff+$", "\xbe"},
      {"(?i)\\xff", "-\xbe"},
      {"(?i)a+\\xff", "A\xbe"},
      {"(?i)\\xffx", "\xbeX"},
  };
  static uint8_t tables[TABLES_LENGTH];
  pcre2_compile_context *cc;
  size_t i;
  int compile, call;

  memcpy(tables, c_tables, TABLES_LENGTH);
  tables[0xbe] = 0xff; /* lcc, as ISO 8859-15's block has it */
  tables[256 + 0xff] = 0xbe;
  tables[256 + 0xbe] = 0xff;
  cc = pcre2_compile_context_create(NULL);
  CHECK(cc != NULL);
  if (cc == NULL) return;
  CHECK(pcre2_set_character_tables(cc, tables) == 0);
  for (i = 0; i < sizeof(cases) / sizeof(cases[0]); i++) {
    for (compile = 0; compile < 3; compile++) {
      int errorcode, misses = 0, first = 0;
      PCRE2_SIZE erroroffset;
      pcre2_code *code =
          pcre2_compile((PCRE2_SPTR)cases[i].pattern, PCRE2_ZERO_TERMINATED,
                        0, &errorcode, &erroroffset, cc);
      pcre2_match_data *md;
      pcre2_code *other;

      CHECK(code != NULL);
      if (code == NULL) continue;
      md = pcre2_match_data_create_from_pattern(code, NULL);
      CHECK(md != NULL);
      for (call = 0; md != NULL && call < 200; call++) {
        int rc = pcre2_match(code, (PCRE2_SPTR)cases[i].subject,
                             strlen(cases[i].subject), 0, 0, md, NULL);
        if (rc <= 0) {
          if (misses == 0) first = call + 1;
          misses++;
        }
      }
      if (misses != 0)
        printf("     %s, compile %d: %d of 200 calls miss, first call %d\n",
               cases[i].pattern, compile, misses, first);
      CHECK(misses == 0);
      pcre2_match_data_free(md);
      pcre2_code_free(code);
      other = pcre2_compile((PCRE2_SPTR) "(?i)[\\xfe\\xbe]x",
                            PCRE2_ZERO_TERMINATED, 0, &errorcode,
                            &erroroffset, cc);
      CHECK(other != NULL);
      pcre2_code_free(other);
    }
  }
  pcre2_compile_context_free(cc);
}

/* 6. `c_tables` with el_GR's sigmas, a case flip that is not its own
inverse: fcc[0xf2] (final sigma) and fcc[0xf3] are 0xd3 (capital sigma),
fcc[0xd3] and lcc[0xd3] are 0xf3. A caseless character not repeated
matches what has its lcc, a repeated one it and its fcc, and the first of
{1,n} is the former (ABI-041, #947). Every answer is libpcre2 10.49's
pcre2_match with the same block; the last two are its answer with
PCRE2_NO_START_OPTIMIZE, as its start-of-match optimization reads fcc.
Those start-of-match rows also match through pcre2_dfa_match, and through
pcre2_match after 300 units, which run the pattern's full compile (#1314):
libpcre2 10.49's answers there with PCRE2_NO_START_OPTIMIZE. */
static int finds(pcre2_compile_context *cc, const char *pattern,
                 const char *subject, size_t length, int dfa) {
  int errorcode, rc = 0;
  int workspace[1000];
  PCRE2_SIZE erroroffset;
  pcre2_match_data *md;
  pcre2_code *code =
      pcre2_compile((PCRE2_SPTR)pattern, PCRE2_ZERO_TERMINATED, 0,
                    &errorcode, &erroroffset, cc);
  CHECK(code != NULL);
  if (code == NULL) return 0;
  md = pcre2_match_data_create_from_pattern(code, NULL);
  CHECK(md != NULL);
  if (md != NULL) {
    rc = dfa ? pcre2_dfa_match(code, (PCRE2_SPTR)subject, length, 0, 0, md,
                               NULL, workspace, 1000)
             : pcre2_match(code, (PCRE2_SPTR)subject, length, 0, 0, md,
                           NULL);
    pcre2_match_data_free(md);
  }
  pcre2_code_free(code);
  return rc;
}

static void one_way_flip(const uint8_t *c_tables) {
  static const struct {
    const char *pattern, *subject;
    int match;
  } cases[] = {
      {"(?i)^\\xf2$", "\xd3", 0},          {"(?i)^\\xf2$", "\xf2", 1},
      {"(?i)^[\\xf2]$", "\xd3", 0},        {"(?i)^\\xf2{1}$", "\xd3", 0},
      {"(?i)\\xf2", "-\xd3", 0},           {"(?i)^\\xf2\\xf2$", "\xd3\xd3", 0},
      {"(?i)^\\xf2+$", "\xd3", 1},         {"(?i)^\\xf2?$", "\xd3", 1},
      {"(?i)^\\xf2{2}$", "\xd3\xd3", 1},   {"(?i)^\\xf2{1,3}$", "\xf2\xd3", 1},
      {"(?i)^\\xf2{1,3}$", "\xd3\xf2", 0}, {"(?i)^\\xf3$", "\xd3", 1},
      {"(?i)^[^\\xf2]$", "\xd3", 0},       {"(?i)^(\\xf2)\\1$", "\xf2\xd3", 0},
      {"(?i)^(\\xf3)\\1$", "\xf3\xd3", 1}, {"^[\\xf2\\xd3]$", "\xd3", 0},
      {"^[\\xf2\\xd3]+$", "\xd3", 1},      {"(?i)(?=\\xf2).", "\xf2", 1},
      {"^[\\xd3\\xf2]$", "\xf2", 1},
  };
  /* Each matches "\xf2"; the unanchored ones match it after 300 units. */
  static const struct {
    const char *pattern;
    int anchored;
  } starts[] = {
      {"(?i)(?=\\xf2).", 0}, {"^[\\xd3\\xf2]$", 1}, {"[\\xd3\\xf2]", 0}};
  static uint8_t tables[TABLES_LENGTH];
  static char long_subject[301];
  pcre2_compile_context *cc;
  size_t i;
  int dfa;

  memcpy(tables, c_tables, TABLES_LENGTH);
  tables[0xd3] = 0xf3;
  tables[256 + 0xf2] = 0xd3;
  tables[256 + 0xf3] = 0xd3;
  tables[256 + 0xd3] = 0xf3;
  cc = pcre2_compile_context_create(NULL);
  CHECK(cc != NULL);
  if (cc == NULL) return;
  CHECK(pcre2_set_character_tables(cc, tables) == 0);
  for (i = 0; i < sizeof(cases) / sizeof(cases[0]); i++) {
    int errorcode, rc;
    PCRE2_SIZE erroroffset;
    pcre2_code *code =
        pcre2_compile((PCRE2_SPTR)cases[i].pattern, PCRE2_ZERO_TERMINATED, 0,
                      &errorcode, &erroroffset, cc);
    pcre2_match_data *md;
    CHECK(code != NULL);
    if (code == NULL) continue;
    md = pcre2_match_data_create_from_pattern(code, NULL);
    CHECK(md != NULL);
    if (md != NULL) {
      rc = pcre2_match(code, (PCRE2_SPTR)cases[i].subject,
                       strlen(cases[i].subject), 0, 0, md, NULL);
      if ((rc > 0) != cases[i].match)
        printf("     %s: rc %d, wanted %s\n", cases[i].pattern, rc,
               cases[i].match ? "a match" : "no match");
      CHECK((rc > 0) == cases[i].match);
      pcre2_match_data_free(md);
    }
    pcre2_code_free(code);
  }
  memset(long_subject, '-', 300);
  long_subject[300] = (char)0xf2;
  for (i = 0; i < sizeof(starts) / sizeof(starts[0]); i++) {
    for (dfa = 0; dfa < 2; dfa++) {
      int rc;
      if (dfa) {
        rc = finds(cc, starts[i].pattern, "\xf2", 1, 1);
        if (rc <= 0)
          printf("     %s: dfa rc %d, wanted a match\n", starts[i].pattern,
                 rc);
        CHECK(rc > 0);
      }
      if (starts[i].anchored) continue;
      rc = finds(cc, starts[i].pattern, long_subject, 301, dfa);
      if (rc <= 0)
        printf("     %s after 300 units: %s rc %d, wanted a match\n",
               starts[i].pattern, dfa ? "dfa" : "match", rc);
      CHECK(rc > 0);
    }
  }
  pcre2_compile_context_free(cc);
}

int main(void) {
  static uint8_t upstream[TABLES_LENGTH + 1];
  uint8_t c_tables[TABLES_LENGTH], ref[TABLES_LENGTH];
  uint32_t length = 0;
  const uint8_t *t;
  static const char *const locales[] = {
      "",                 "C.UTF-8",          "C.utf8",
      "en_US.UTF-8",      "en_US.ISO-8859-1", "en_US.iso88591",
      "fr_FR.ISO-8859-1", "fr_FR.iso88591",   "de_DE.ISO-8859-1",
      "de_DE.iso88591",   "fr_FR",            "de_DE",
  };
  const char *changed = NULL;
  size_t i;

  CHECK(pcre2_config(PCRE2_CONFIG_TABLES_LENGTH, &length) == 0);
  CHECK(length == TABLES_LENGTH);

  /* 1. The C locale (the default for a program that never calls
  setlocale) against upstream's file. */
  CHECK(read_fixture(upstream, (int)sizeof(upstream)) == TABLES_LENGTH);
  t = pcre2_maketables(NULL);
  CHECK(t != NULL);
  if (t != NULL) {
    CHECK(memcmp(t, upstream, TABLES_LENGTH) == 0);
    memcpy(c_tables, t, TABLES_LENGTH);
    pcre2_maketables_free(NULL, t);
  }
  reference(ref);
  CHECK(memcmp(ref, upstream, TABLES_LENGTH) == 0);

  /* 2. Other locales. */
  for (i = 0; i < sizeof(locales) / sizeof(locales[0]); i++) {
    const char *name = setlocale(LC_CTYPE, locales[i]);
    int same;
    if (name == NULL) continue;
    t = pcre2_maketables(NULL);
    if (t == NULL) {
      printf("FAIL pcre2_maketables in locale '%s' gave NULL\n", name);
      failures++;
      continue;
    }
    reference(ref);
    same = memcmp(t, ref, TABLES_LENGTH) == 0;
    printf("%s locale '%s' (asked '%s') equals the <ctype.h> reference\n",
           same ? "ok  " : "FAIL", name, locales[i]);
    if (!same) failures++;
    if (changed == NULL && memcmp(t, c_tables, TABLES_LENGTH) != 0) {
      changed = locales[i];
      printf("ok   locale '%s' changes the ctype bits\n", name);
    }
    pcre2_maketables_free(NULL, t);
  }
  setlocale(LC_CTYPE, "C");
  if (changed == NULL) {
    const char *expect = getenv("CG_PCRE2_EXPECT_LATIN1_LOCALE");
    if (expect != NULL && *expect != '\0') {
      printf("FAIL no installed locale changes the C locale's tables, but "
             "CG_PCRE2_EXPECT_LATIN1_LOCALE is set\n");
      failures++;
    } else {
      printf("SKIP maketables-locale: no installed locale changes the C "
             "locale's tables\n");
    }
  }

  /* 3. A general context's allocator. */
  {
    pcre2_general_context *gc =
        pcre2_general_context_create(count_malloc, count_free, &counts);
    CHECK(gc != NULL);
    t = pcre2_maketables(gc);
    CHECK(t != NULL && memcmp(t, c_tables, TABLES_LENGTH) == 0);
    CHECK(counts.mallocs == 2 && counts.frees == 0);
    pcre2_maketables_free(gc, t);
    CHECK(counts.frees == 1);

    /* The block works as a compile context's tables. */
    t = pcre2_maketables(gc);
    {
      pcre2_compile_context *cc = pcre2_compile_context_create(gc);
      CHECK(cc != NULL);
      CHECK(pcre2_set_character_tables(cc, t) == 0);
      CHECK(pcre2_set_character_tables(cc, NULL) == 0);
      pcre2_compile_context_free(cc);
    }
    pcre2_maketables_free(gc, t);

    /* Negative: a failing allocator gives NULL. */
    counts.fail = 1;
    CHECK(pcre2_maketables(gc) == NULL);
    counts.fail = 0;
    pcre2_maketables_free(gc, NULL); /* reaches count_free, as upstream */
    pcre2_maketables_free(NULL, NULL);
    pcre2_general_context_free(gc);
    CHECK(counts.mallocs == counts.frees);
  }

  /* 4. A general context without its magic word (ABI-037): the free
  returns without freeing the tables, which stay readable, and without
  writing to the context. */
  {
    static uint64_t foreign[8];
    t = pcre2_maketables(NULL);
    CHECK(t != NULL);
    if (t != NULL) {
      pcre2_maketables_free((pcre2_general_context *)foreign, t);
      CHECK(foreign[0] == 0 && foreign[4] == 0);
      CHECK(memcmp(t, c_tables, TABLES_LENGTH) == 0);
      pcre2_maketables_free(NULL, t);
    }
  }

  caseless_ff(c_tables);
  one_way_flip(c_tables);

  return report();
}
