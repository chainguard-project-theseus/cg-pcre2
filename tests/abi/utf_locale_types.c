/* tests/abi/utf_locale_types.c: in UTF-8 mode without UCP, a character
type follows the caller's tables for the characters 128-255 on every path
(ABI-040, #966), through include/pcre2.h (ci/abi.sh).

The tables are the C locale's block from pcre2_maketables with U+00C4 (Ä)
made a word character, as ISO 8859-1 locales make it: its bit in the
cbits word map and ctype_word in ctypes. Under them `\w` matches Ä and
`\W` does not, alone or repeated, in pcre2_match and pcre2_dfa_match,
with the start-up optimizations on and off.

Every check prints a line; the exit status is the number of failures. */

#define PCRE2_CODE_UNIT_WIDTH 8
#include <pcre2.h>

#include <stdint.h>
#include <stdio.h>
#include <string.h>

#include "check.h"

#define TABLES_LENGTH 1088
/* pcre2_internal.h's offsets: cbits after lcc and fcc, the word map at
   cbit_word, ctypes after the ten maps, and ctype_word's bit. */
#define CBITS_OFFSET 512
#define CBIT_WORD 160
#define CTYPES_OFFSET 832
#define CTYPE_WORD 0x10

/* Whether `pattern` matches "Ä" through pcre2_match (dfa 0) or
   pcre2_dfa_match (dfa 1): 1 for a match, 0 for no match, -1 for another
   result. */
static int matches(pcre2_compile_context *cc, const char *pattern, uint32_t options, int dfa) {
  int errorcode, rc, workspace[64];
  PCRE2_SIZE erroroffset;
  pcre2_code *code = pcre2_compile((PCRE2_SPTR)pattern, PCRE2_ZERO_TERMINATED,
                                   PCRE2_UTF | options, &errorcode, &erroroffset, cc);
  pcre2_match_data *md;
  if (code == NULL) return -1;
  md = pcre2_match_data_create_from_pattern(code, NULL);
  if (md == NULL) {
    pcre2_code_free(code);
    return -1;
  }
  if (dfa)
    rc = pcre2_dfa_match(code, (PCRE2_SPTR) "\xc3\x84", 2, 0, 0, md, NULL, workspace, 64);
  else
    rc = pcre2_match(code, (PCRE2_SPTR) "\xc3\x84", 2, 0, 0, md, NULL);
  pcre2_match_data_free(md);
  pcre2_code_free(code);
  return rc > 0 ? 1 : rc == PCRE2_ERROR_NOMATCH ? 0 : -1;
}

int main(void) {
  static const struct {
    const char *pattern;
    int want;
  } cases[] = {
      {"\\w", 1},   {"^\\w$", 1},  {"\\w+", 1},    {"^\\w+$", 1},
      {"\\W", 0},   {"^\\W$", 0},  {"^\\W+$", 0},  {"^\\W{1,2}$", 0},
      {"[\\w]", 1}, {"[\\W]", 0},
  };
  static uint8_t tables[TABLES_LENGTH];
  const uint8_t *c_tables = pcre2_maketables(NULL);
  pcre2_compile_context *cc;
  size_t i;

  CHECK(c_tables != NULL);
  if (c_tables == NULL) return report();
  memcpy(tables, c_tables, TABLES_LENGTH);
  pcre2_maketables_free(NULL, c_tables);
  tables[CBITS_OFFSET + CBIT_WORD + 0xc4 / 8] |= (uint8_t)(1u << (0xc4 & 7));
  tables[CTYPES_OFFSET + 0xc4] |= CTYPE_WORD;
  cc = pcre2_compile_context_create(NULL);
  CHECK(cc != NULL);
  if (cc == NULL) return report();
  CHECK(pcre2_set_character_tables(cc, tables) == 0);

  for (i = 0; i < sizeof(cases) / sizeof(cases[0]); i++) {
    int dfa, nso;
    for (dfa = 0; dfa < 2; dfa++)
      for (nso = 0; nso < 2; nso++) {
        int got = matches(cc, cases[i].pattern, nso ? PCRE2_NO_START_OPTIMIZE : 0, dfa);
        if (got != cases[i].want)
          printf("     %s on U+00C4, %s%s: got %d, wanted %d\n", cases[i].pattern,
                 dfa ? "pcre2_dfa_match" : "pcre2_match",
                 nso ? ", NO_START_OPTIMIZE" : "", got, cases[i].want);
        CHECK(got == cases[i].want);
      }
  }
  pcre2_compile_context_free(cc);
  return report();
}
