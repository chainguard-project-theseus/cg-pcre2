/* tests/abi/wide/unchecked_surrogate.c: in a UTF subject matched with
PCRE2_NO_UTF_CHECK, a lone U+D800 is one character for every reader
(ABI-042, #804).

ci/abi.sh builds this once per width (16 and 32), and runs every case
through pcre2_match and pcre2_dfa_match. At 32 bits every answer is
libpcre2 10.49's. At 16 bits libpcre2's readers disagree (its interpreter's
decoding items read U+D800 and the next unit as one character, U+10041
before 'A', while its `.` steps over U+D800 alone, and its DFA and JIT
differ again); cg-pcre2 gives every reader and matcher the interpreter's
`.` answer. Every check prints a line; the exit status is the number of
failures. */

#ifndef PCRE2_CODE_UNIT_WIDTH
#error "build with -DPCRE2_CODE_UNIT_WIDTH=16 or 32"
#endif
#include <pcre2.h>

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

/* The match of `pattern` (UTF and UCP) in the n units of `s` with
PCRE2_NO_UTF_CHECK, from pcre2_match or (dfa) pcre2_dfa_match, whose
first answer is its longest: its end, or -1 for no match (or an error),
and its start in *start. */
static long end_of(const char *pattern, const PCRE2_UCHAR *s, size_t n,
                   int dfa, long *start) {
  PCRE2_UCHAR p[32];
  size_t i, len = strlen(pattern);
  int errorcode, rc;
  PCRE2_SIZE erroroffset;
  long end = -1;
  pcre2_code *code;
  pcre2_match_data *md;

  for (i = 0; i <= len && i < sizeof(p) / sizeof(p[0]); i++)
    p[i] = (PCRE2_UCHAR)(unsigned char)pattern[i];
  code = pcre2_compile(p, len, PCRE2_UTF | PCRE2_UCP, &errorcode,
                       &erroroffset, NULL);
  CHECK(code != NULL);
  if (code == NULL) return -1;
  md = pcre2_match_data_create_from_pattern(code, NULL);
  CHECK(md != NULL);
  if (md != NULL) {
    int workspace[64];
    rc = dfa ? pcre2_dfa_match(code, s, n, 0, PCRE2_NO_UTF_CHECK, md, NULL,
                               workspace, 64)
             : pcre2_match(code, s, n, 0, PCRE2_NO_UTF_CHECK, md, NULL);
    if (rc > 0) {
      PCRE2_SIZE *ov = pcre2_get_ovector_pointer(md);
      *start = (long)ov[0];
      end = (long)ov[1];
    }
    pcre2_match_data_free(md);
  }
  pcre2_code_free(code);
  return end;
}

int main(void) {
  static const PCRE2_UCHAR lone[] = {0xd800, 'A'};
  static const PCRE2_UCHAR after_x[] = {'x', 0xd800, 'A'};
  static const struct {
    const char *pattern;
    const PCRE2_UCHAR *subject;
    size_t n;
    long start, end; /* end -1: no match */
  } cases[] = {
      {"^\\w", lone, 2, 0, -1},   {"^\\W", lone, 2, 0, 1},
      {"^.", lone, 2, 0, 1},      {"^..", lone, 2, 0, 2},
      {"^[^a]", lone, 2, 0, 1},   {"^\\X", lone, 2, 0, 1},
      {"x\\b", after_x, 3, 0, 1}, {"^.\\w", after_x, 3, -1, -1},
  };
  size_t i;
  int dfa;

  for (dfa = 0; dfa < 2; dfa++)
    for (i = 0; i < sizeof(cases) / sizeof(cases[0]); i++) {
      long start = -1;
      long end =
          end_of(cases[i].pattern, cases[i].subject, cases[i].n, dfa, &start);
      if (end != cases[i].end || (end >= 0 && start != cases[i].start))
        printf("     %s%s: [%ld, %ld], wanted [%ld, %ld]\n", cases[i].pattern,
               dfa ? " (dfa)" : "", start, end, cases[i].start, cases[i].end);
      CHECK(end == cases[i].end && (end < 0 || start == cases[i].start));
    }
  printf("%s: %d failure(s)\n", failures ? "FAIL" : "PASS", failures);
  return failures;
}
