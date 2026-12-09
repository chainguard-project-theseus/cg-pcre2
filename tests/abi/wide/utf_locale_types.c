/* tests/abi/wide/utf_locale_types.c: in UTF-16 and UTF-32 mode without
UCP, a character type follows the caller's tables for the characters
128-255 on every path (ABI-040, #1800), through include/pcre2.h
(ci/abi.sh).

ci/abi.sh builds this file with -DPCRE2_CODE_UNIT_WIDTH=16 against
-lpcre2-16 and with =32 against -lpcre2-32; tests/abi/utf_locale_types.c
is the 8-bit library's. The tables are the C locale's block from
pcre2_maketables with U+00C4 (Ä) and U+00E9 (é) made word characters, as
ISO 8859-1 locales make them: their bits in the cbits word map and
ctype_word in ctypes. Each row runs through pcre2_match, pcre2_match with
PCRE2_NO_START_OPTIMIZE, pcre2_dfa_match and, after pcre2_jit_compile,
pcre2_jit_match. cg-pcre2 gives `want` on every path. libpcre2 10.49's
pcre2_match tests a code unit against 128 in a repeat's minimum, so every
character from 128 to 255 is \W there and never \w; its DFA and JIT test
the tables. Two checks read PCRE2_INFO_FIRSTBITMAP: at this width the
start bitmap follows the type's own map in both libraries, U+00C4's bit
set for `\w+` and clear for `\W+` (in UTF-8 upstream's reads the space
map instead). Built against Wolfi's libpcre2 (cc -DUPSTREAM
-DPCRE2_CODE_UNIT_WIDTH=16 ... -lpcre2-16, or 32), every check passes too,
with `up` and `up_nso` for its pcre2_match. Every check prints a line; the
exit status is the number of failures. */

#ifndef PCRE2_CODE_UNIT_WIDTH
#error "build with -DPCRE2_CODE_UNIT_WIDTH=16 or 32"
#endif
#include <pcre2.h>

#include <stdint.h>
#include <stdio.h>
#include <string.h>

#include "../check.h"

#if PCRE2_CODE_UNIT_WIDTH != 16 && PCRE2_CODE_UNIT_WIDTH != 32
#error "this test is for the 16- and 32-bit libraries"
#endif

#define TABLES_LENGTH 1088
/* pcre2_internal.h's offsets: cbits after lcc and fcc, the word map at
   cbit_word, ctypes after the ten maps, and ctype_word's bit. */
#define CBITS_OFFSET 512
#define CBIT_WORD 160
#define CTYPES_OFFSET 832
#define CTYPE_WORD 0x10

/* One row: the pattern, its subject's characters (0 ends a shorter one),
   cg-pcre2's answer on every path (libpcre2's from pcre2_dfa_match and
   pcre2_jit_match), and libpcre2's from pcre2_match without and with
   PCRE2_NO_START_OPTIMIZE. 1 is a match, 0 no match. */
static const struct {
  const char *pattern;
  uint32_t subject[3];
  int want, up, up_nso;
} rows[] = {
    {"^\\w$", {0xc4}, 1, 1, 1},
    {"^\\w*$", {0xc4}, 1, 1, 1},
    {"^[\\w]+$", {0xc4}, 1, 1, 1},
    {"^\\w+$", {0xc4}, 1, 0, 0},
    {"^\\w+$", {0xe9}, 1, 0, 0},
    {"^\\w{2}$", {0xc4, 0xc4}, 1, 0, 0},
    {"^\\w+$", {0x41, 0xc4}, 1, 1, 1},
    {"^\\w+$", {0xc4, 0x41}, 1, 0, 0},
    {"^\\w+\\b", {0xc4, 0x20}, 1, 0, 0},
    {"^\\w+\\s?$", {0xc4}, 1, 0, 0},
    {"^\\W$", {0xc4}, 0, 0, 0},
    {"^\\W+$", {0xc4}, 0, 0, 1},
    {"^\\W{2}$", {0xc4, 0xc4}, 0, 0, 1},
};

#define NROWS (sizeof rows / sizeof rows[0])

/* Path k: 0 pcre2_match, 1 with PCRE2_NO_START_OPTIMIZE, 2 pcre2_dfa_match,
   3 pcre2_jit_match. */
static const char *const path_name[] = {"pcre2_match", "pcre2_match, NO_START_OPTIMIZE",
                                        "pcre2_dfa_match", "pcre2_jit_match"};

#ifdef UPSTREAM
#define WANT(r, k) ((k) == 0 ? (r)->up : (k) == 1 ? (r)->up_nso : (r)->want)
#else
#define WANT(r, k) ((void)(k), (r)->want)
#endif

/* Row r's answer on path k: 1 for a match, 0 for no match, -1 for another
   result (a compile, JIT compile or match error). */
static int run(pcre2_compile_context *cc, size_t r, int k) {
  PCRE2_UCHAR pattern[32], subject[3];
  size_t plen = strlen(rows[r].pattern), slen = 0, i;
  int errorcode, rc, workspace[64];
  PCRE2_SIZE erroroffset;
  pcre2_code *code;
  pcre2_match_data *md;

  for (i = 0; i < plen; i++) pattern[i] = (PCRE2_UCHAR)(unsigned char)rows[r].pattern[i];
  while (slen < 3 && rows[r].subject[slen] != 0) {
    subject[slen] = (PCRE2_UCHAR)rows[r].subject[slen];
    slen++;
  }
  code = pcre2_compile(pattern, plen, PCRE2_UTF | (k == 1 ? PCRE2_NO_START_OPTIMIZE : 0),
                       &errorcode, &erroroffset, cc);
  if (code == NULL) return -1;
  md = pcre2_match_data_create_from_pattern(code, NULL);
  if (md == NULL) {
    pcre2_code_free(code);
    return -1;
  }
  if (k == 3)
    rc = pcre2_jit_compile(code, PCRE2_JIT_COMPLETE) != 0
             ? -1000
             : pcre2_jit_match(code, subject, slen, 0, 0, md, NULL);
  else if (k == 2)
    rc = pcre2_dfa_match(code, subject, slen, 0, 0, md, NULL, workspace, 64);
  else
    rc = pcre2_match(code, subject, slen, 0, 0, md, NULL);
  pcre2_match_data_free(md);
  pcre2_code_free(code);
  return rc > 0 ? 1 : rc == PCRE2_ERROR_NOMATCH ? 0 : -1;
}

/* The bit for character c in `pattern`'s PCRE2_INFO_FIRSTBITMAP (UTF, start-up
   optimizations on): 1 set, 0 clear, -1 no bitmap or an error. */
static int first_bit(pcre2_compile_context *cc, const char *pattern, unsigned c) {
  PCRE2_UCHAR p[32];
  size_t plen = strlen(pattern), i;
  int errorcode, bit = -1;
  PCRE2_SIZE erroroffset;
  const uint8_t *bitmap = NULL;
  pcre2_code *code;

  for (i = 0; i < plen; i++) p[i] = (PCRE2_UCHAR)(unsigned char)pattern[i];
  code = pcre2_compile(p, plen, PCRE2_UTF, &errorcode, &erroroffset, cc);
  if (code == NULL) return -1;
  if (pcre2_pattern_info(code, PCRE2_INFO_FIRSTBITMAP, &bitmap) == 0 && bitmap != NULL)
    bit = (bitmap[c / 8] >> (c & 7)) & 1;
  pcre2_code_free(code);
  return bit;
}

int main(void) {
  static uint8_t tables[TABLES_LENGTH];
  static const unsigned word[] = {0xc4, 0xe9};
  const uint8_t *c_tables = pcre2_maketables(NULL);
  pcre2_compile_context *cc;
  size_t r, i;

  CHECK(c_tables != NULL);
  if (c_tables == NULL) return report();
  memcpy(tables, c_tables, TABLES_LENGTH);
  pcre2_maketables_free(NULL, c_tables);
  for (i = 0; i < sizeof word / sizeof word[0]; i++) {
    tables[CBITS_OFFSET + CBIT_WORD + word[i] / 8] |= (uint8_t)(1u << (word[i] & 7));
    tables[CTYPES_OFFSET + word[i]] |= CTYPE_WORD;
  }
  cc = pcre2_compile_context_create(NULL);
  CHECK(cc != NULL);
  if (cc == NULL) return report();
  CHECK(pcre2_set_character_tables(cc, tables) == 0);

  for (r = 0; r < NROWS; r++) {
    int k;
    for (k = 0; k < 4; k++) {
      int got = run(cc, r, k), want = WANT(&rows[r], k);
      if (got != want)
        printf("     %d: %s on U+%04X%s, %s: got %d, wanted %d\n", PCRE2_CODE_UNIT_WIDTH,
               rows[r].pattern, (unsigned)rows[r].subject[0], rows[r].subject[1] ? "..." : "",
               path_name[k], got, want);
      CHECK(got == want);
    }
  }

  /* The start bitmap follows the type's own map at this width, in both
     libraries: U+00C4's bit is set for \w and clear for \W. */
  CHECK(first_bit(cc, "\\w+", 0xc4) == 1);
  CHECK(first_bit(cc, "\\W+", 0xc4) == 0);
  pcre2_compile_context_free(cc);
  return report();
}
