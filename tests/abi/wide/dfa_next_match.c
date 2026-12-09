/* tests/abi/wide/dfa_next_match.c: pcre2_next_match after pcre2_dfa_match
(ci/abi.sh, #1804).

A multi-width program (PCRE2_CODE_UNIT_WIDTH 0, linked with -lpcre2-8
-lpcre2-16 -lpcre2-32). libpcre2 10.49's pcre2_dfa_match records its start
offset in the match data on a match, a partial match and a no match, and
pcre2_next_match reads it to tell a non-empty match that ends at the start
offset. So the answer after a DFA match does not depend on the start
offset an earlier pcre2_match or pcre2_jit_match into the same block used.
Each row primes a block, runs pcre2_dfa_match for "a*" on "a" at 0 (one
match, 0 to 1), and wants pcre2_next_match to give 1, start 1, options 0.
Then a global loop over "\0a\0" with pcre2_dfa_match and pcre2_next_match,
on a block pcre2_match last used at offset 2, wants upstream's four
matches. Built against Wolfi's libpcre2 (cc -DUPSTREAM ... -lpcre2-8
-lpcre2-16 -lpcre2-32), every check passes too. Every check prints a line;
the exit status is the number of failures. */

#define PCRE2_CODE_UNIT_WIDTH 0
#include <pcre2.h>

#include <stddef.h>
#include <stdint.h>
#include <stdio.h>

#include "../check.h"

/* How a row primes the block before the DFA runs. */
enum prime { FRESH, MATCH_AT_1, NOTEMPTY_AT_1, JIT_NOTEMPTY_AT_1, PRIMES };

#define DEFINE_WIDTH(W)                                                                       \
  static pcre2_code_##W *comp_##W(const char *p) {                                            \
    PCRE2_UCHAR##W pat[16];                                                                   \
    size_t n = 0;                                                                             \
    int err;                                                                                  \
    PCRE2_SIZE off;                                                                           \
    for (; p[n] != 0; n++) pat[n] = (PCRE2_UCHAR##W)(unsigned char)p[n];                      \
    return pcre2_compile_##W(pat, n, 0, &err, &off, NULL);                                    \
  }                                                                                           \
                                                                                              \
  static void run_##W(void) {                                                                 \
    static const PCRE2_UCHAR##W a[] = {'a'}, nul_a_nul[] = {0, 'a', 0};                       \
    pcre2_code_##W *re = comp_##W("a*");                                                      \
    int ws[100], p;                                                                           \
    CHECK(re != NULL);                                                                        \
    if (re == NULL) return;                                                                   \
    for (p = 0; p < PRIMES; p++) {                                                            \
      pcre2_match_data_##W *md = pcre2_match_data_create_##W(4, NULL);                        \
      PCRE2_SIZE start = 77, *ov = pcre2_get_ovector_pointer_##W(md);                         \
      uint32_t opts = 77;                                                                     \
      int rc;                                                                                 \
      printf("== width %d, prime %d\n", W, p);                                                \
      if (p == MATCH_AT_1) {                                                                  \
        CHECK(pcre2_match_##W(re, a, 1, 1, 0, md, NULL) == 1 && ov[0] == 1 && ov[1] == 1);    \
      } else if (p == NOTEMPTY_AT_1) {                                                        \
        CHECK(pcre2_match_##W(re, a, 1, 1, PCRE2_NOTEMPTY_ATSTART, md, NULL) ==               \
              PCRE2_ERROR_NOMATCH);                                                           \
      } else if (p == JIT_NOTEMPTY_AT_1) {                                                    \
        /* The last row: pcre2_jit_compile changes `re` for the rest. */                      \
        if (pcre2_jit_compile_##W(re, PCRE2_JIT_COMPLETE) == 0)                               \
          CHECK(pcre2_jit_match_##W(re, a, 1, 1, PCRE2_NOTEMPTY_ATSTART, md, NULL) ==         \
                PCRE2_ERROR_NOMATCH);                                                         \
        else                                                                                  \
          CHECK(pcre2_match_##W(re, a, 1, 1, PCRE2_NOTEMPTY_ATSTART, md, NULL) ==             \
                PCRE2_ERROR_NOMATCH);                                                         \
      }                                                                                       \
      rc = pcre2_dfa_match_##W(re, a, 1, 0, 0, md, NULL, ws, 100);                            \
      CHECK(rc == 1 && ov[0] == 0 && ov[1] == 1);                                             \
      CHECK(pcre2_next_match_##W(md, &start, &opts) == 1 && start == 1 && opts == 0);         \
      pcre2_match_data_free_##W(md);                                                          \
    }                                                                                         \
    {                                                                                         \
      /* The shared block: pcre2_match at 2 (an empty match at 2), then                       \
         the DFA from 0 through pcre2_next_match. */                                          \
      pcre2_match_data_##W *md = pcre2_match_data_create_##W(4, NULL);                        \
      PCRE2_SIZE start = 0, *ov = pcre2_get_ovector_pointer_##W(md), got[8];                  \
      uint32_t opts = 0;                                                                      \
      int n = 0;                                                                              \
      printf("== width %d, shared block\n", W);                                               \
      CHECK(pcre2_match_##W(re, nul_a_nul, 3, 2, 0, md, NULL) == 1 && ov[0] == 2 &&           \
            ov[1] == 2);                                                                      \
      while (n < 8 && pcre2_dfa_match_##W(re, nul_a_nul, 3, start, opts, md, NULL, ws, 100) > \
                          0) {                                                                \
        got[n++] = ov[0] * 10 + ov[1];                                                        \
        if (!pcre2_next_match_##W(md, &start, &opts)) break;                                  \
      }                                                                                       \
      CHECK(n == 4 && got[0] == 0 && got[1] == 12 && got[2] == 22 && got[3] == 33);           \
      pcre2_match_data_free_##W(md);                                                          \
    }                                                                                         \
    pcre2_code_free_##W(re);                                                                  \
  }

DEFINE_WIDTH(8)
DEFINE_WIDTH(16)
DEFINE_WIDTH(32)

int main(void) {
  run_8();
  run_16();
  run_32();
  return report();
}
