/* tests/abi/substitute.c: pcre2_substitute and pcre2_next_match through
include/pcre2.h (ci/abi.sh): the replacement language, every option, the
OVERFLOW_LENGTH sizing protocol, the callouts, mod-auth-openidc's call
sequence, the caller's character tables, and the negative cases (every short buffer, bad replacement syntax,
bad arguments), each of which must return upstream's code and write nothing
past the buffer. The expectations are libpcre2 10.49's; built with
-DUPSTREAM the file runs against the real library, skipping the checks of
cg-pcre2's own refusals of what upstream leaves undefined. Every check prints a
line; the exit status is the number of failures. */

#define PCRE2_CODE_UNIT_WIDTH 8
#include <pcre2.h>

#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

#include "check.h"

#define G PCRE2_SUBSTITUTE_GLOBAL
#define X PCRE2_SUBSTITUTE_EXTENDED
#define OVF PCRE2_SUBSTITUTE_OVERFLOW_LENGTH
#define FILL 0xa5

static pcre2_code *comp(const char *pattern, uint32_t options) {
  int err;
  PCRE2_SIZE off;
  pcre2_code *re = pcre2_compile((PCRE2_SPTR)pattern, PCRE2_ZERO_TERMINATED,
                                 options, &err, &off, NULL);
  if (re == NULL) {
    printf("FAIL compile %s: %d at %zu\n", pattern, err, (size_t)off);
    failures++;
  }
  return re;
}

static unsigned char out[512];
static PCRE2_SIZE outlen;

/* Runs one substitution into `out` with a buffer of `size` units (the rest
   of `out` filled with FILL); returns the code, leaving the length in
   `outlen`. */
static int sub_ctx(pcre2_code *re, const char *subject, uint32_t options,
                   const char *replacement, PCRE2_SIZE size,
                   pcre2_match_data *md, pcre2_match_context *mc) {
  memset(out, FILL, sizeof out);
  outlen = size;
  return pcre2_substitute(re, (PCRE2_SPTR)subject, PCRE2_ZERO_TERMINATED, 0,
                          options, md, mc, (PCRE2_SPTR)replacement,
                          PCRE2_ZERO_TERMINATED, out, &outlen);
}

static int sub(pcre2_code *re, const char *subject, uint32_t options,
               const char *replacement) {
  return sub_ctx(re, subject, options, replacement, 256, NULL, NULL);
}

/* The result is `rc` substitutions giving `want` (NUL-terminated in the
   buffer). */
static int is(int rc, int want_rc, const char *want) {
  return rc == want_rc && outlen == strlen(want) &&
         memcmp(out, want, outlen + 1) == 0;
}

/* Nothing was written at or after `size`. */
static int untouched_from(PCRE2_SIZE size) {
  for (size_t i = size; i < sizeof out; i++)
    if (out[i] != FILL) return 0;
  return 1;
}

static void syntax(void) {
  pcre2_code *re = comp("a(b)c(d)?e", 0);
  CHECK(is(sub(re, "xabcdey", 0, "<$1|${2}|$0|$&>"), 1, "x<b|d|abcde|abcde>y"));
  CHECK(is(sub(re, "xabcdey", 0, "$$1"), 1, "x$1y"));
  CHECK(is(sub(re, "xabcdey", 0, "[$`|$'|$_]"), 1, "x[x|y|xabcdey]y"));
  CHECK(is(sub(re, "xabcey", 0, "[$+]"), 1, "x[b]y"));
  CHECK(is(sub(re, "abcde abcde", G, "<$2>"), 2, "<d> <d>"));
  pcre2_code_free(re);

  re = comp("(?<first>a)(?<second>b)?", 0);
  CHECK(is(sub(re, "ab", 0, "$second${first}$<second>"), 1, "bab"));
  CHECK(is(sub(re, "ab", X, "\\g<second>\\g<1>\\g<0>"), 1, "baab"));
  pcre2_code_free(re);

  /* Duplicate names: the first group that is set. */
  re = comp("(?<n>a)|(?<n>b)", PCRE2_DUPNAMES);
  CHECK(is(sub(re, "b", 0, "[$n]"), 1, "[b]"));
  pcre2_code_free(re);

  /* Extended: escapes, \Q..\E, conditional substitutions. */
  re = comp("(a)(b)?", 0);
  CHECK(is(sub(re, "a", X, "\\x41\\x{42}\\o{103}\\104\\n\\t\\$\\\\"), 1,
           "ABCD\n\t$\\"));
  CHECK(is(sub(re, "a", X, "\\Q$1\\E$1"), 1, "$1a"));
  CHECK(is(sub(re, "a", X, "${2:-none}|${1:-none}"), 1, "none|a"));
  CHECK(is(sub(re, "a", X, "${2:+set:unset}|${1:+set:unset}"), 1,
           "unset|set"));
  CHECK(is(sub(re, "ab", X, "${1:+<${2:+$2:no}>}"), 1, "<b>"));
  /* Without EXTENDED, a backslash is literal. */
  CHECK(is(sub(re, "a", 0, "\\x41"), 1, "\\x41"));
  pcre2_code_free(re);

  /* Case forcing. */
  re = comp("(\\w+) (\\w+)", 0);
  CHECK(is(sub(re, "hello WORLD", X, "\\U$1\\E \\L$2"), 1, "HELLO world"));
  CHECK(is(sub(re, "hello WORLD", X, "\\u$1 \\l$2"), 1, "Hello wORLD"));
  CHECK(is(sub(re, "hELLO wORLD", X, "\\u\\L$1 \\l\\U$2"), 1, "Hello wORLD"));
  pcre2_code_free(re);
  /* UTF case forcing is upstream's "other case" rule: U+00DF uppercases to
     U+1E9E and U+01C5 (title case) lowercases to U+01C6. */
  re = comp("(.)(.)", PCRE2_UTF);
  CHECK(is(sub(re, "\xc3\x9f\xc7\x85", X, "\\U$1\\L$2"), 1,
           "\xe1\xba\x9e\xc7\x86"));
  pcre2_code_free(re);
}

static void options(void) {
  pcre2_code *re = comp("(a)(x)?", 0);
  /* UNSET_EMPTY: an unset group is empty instead of an error. */
  CHECK(sub(re, "ab", 0, "[$2]") == PCRE2_ERROR_UNSET);
  CHECK(is(sub(re, "ab", PCRE2_SUBSTITUTE_UNSET_EMPTY, "[$2]"), 1, "[]b"));
  /* UNKNOWN_UNSET: an unknown group is unset. */
  CHECK(sub(re, "ab", 0, "[$5]") == PCRE2_ERROR_NOSUBSTRING);
  CHECK(sub(re, "ab", PCRE2_SUBSTITUTE_UNKNOWN_UNSET, "[$5]") ==
        PCRE2_ERROR_UNSET);
  CHECK(is(sub(re, "ab",
               PCRE2_SUBSTITUTE_UNKNOWN_UNSET | PCRE2_SUBSTITUTE_UNSET_EMPTY,
               "[$5${nosuch}]"),
           1, "[]b"));
  /* LITERAL: no interpretation at all. */
  CHECK(is(sub(re, "ab", PCRE2_SUBSTITUTE_LITERAL | X, "$1\\n"), 1, "$1\\nb"));
  /* REPLACEMENT_ONLY: only the replacements are output. */
  CHECK(is(sub(re, "xaya", G | PCRE2_SUBSTITUTE_REPLACEMENT_ONLY, "<$1>"), 2,
           "<a><a>"));
  /* No match: the subject is copied, 0 substitutions. */
  CHECK(is(sub(re, "zzz", G, "q"), 0, "zzz"));
  pcre2_code_free(re);

  /* GLOBAL with empty matches (the pcre2_next_match rules). */
  re = comp("x*", 0);
  CHECK(is(sub(re, "abc", G, "-"), 4, "-a-b-c-"));
  CHECK(is(sub(re, "xxa", G, "-"), 3, "--a-"));
  pcre2_code_free(re);
  re = comp("", 0);
  CHECK(is(sub(re, "a\r\nb", G, "."), 5, ".a.\r.\n.b."));
  pcre2_code_free(re);

  /* A start offset: the text before it is copied unchanged. */
  re = comp("a", 0);
  memset(out, FILL, sizeof out);
  outlen = sizeof out;
  CHECK(pcre2_substitute(re, (PCRE2_SPTR) "aaa", 3, 1, G, NULL, NULL,
                         (PCRE2_SPTR) "b", 1, out, &outlen) == 2 &&
        outlen == 3 && memcmp(out, "abb", 4) == 0);
  /* NULL subject and replacement with length 0 are empty strings. */
  outlen = sizeof out;
  CHECK(pcre2_substitute(re, NULL, 0, 0, 0, NULL, NULL, NULL, 0, out,
                         &outlen) == 0 &&
        outlen == 0 && out[0] == 0);
  pcre2_code_free(re);
}

/* The OVERFLOW_LENGTH protocol, and every short buffer. */
static void sizing(void) {
  pcre2_code *re = comp("b", 0);
  const char *subject = "abcabc";
  const char *want = "aXYZcaXYZc";
  PCRE2_SIZE needed = strlen(want) + 1;
  CHECK(is(sub(re, subject, G, "XYZ"), 2, want));
  /* The exact size fits. */
  CHECK(sub_ctx(re, subject, G, "XYZ", needed, NULL, NULL) == 2 &&
        outlen == needed - 1 && untouched_from(needed));
  /* Negative: every size from 0 to needed-1 is NOMEMORY with the length
     needed (OVERFLOW_LENGTH) or PCRE2_UNSET (without), and nothing is
     written past the buffer. */
  int all_ok = 1;
  for (PCRE2_SIZE size = 0; size < needed; size++) {
    int rc = sub_ctx(re, subject, G | OVF, "XYZ", size, NULL, NULL);
    if (rc != PCRE2_ERROR_NOMEMORY || outlen != needed ||
        !untouched_from(size)) {
      printf("     size %zu: rc %d len %zu\n", (size_t)size, rc,
             (size_t)outlen);
      all_ok = 0;
    }
    rc = sub_ctx(re, subject, G, "XYZ", size, NULL, NULL);
    if (rc != PCRE2_ERROR_NOMEMORY || outlen != PCRE2_UNSET ||
        !untouched_from(size)) {
      printf("     size %zu (no OVF): rc %d len %zu\n", (size_t)size, rc,
             (size_t)outlen);
      all_ok = 0;
    }
  }
  CHECK(all_ok);
  /* The same with case forcing, which writes through its own path. */
  needed = strlen("aXYZcaXYZc") + 1;
  all_ok = 1;
  for (PCRE2_SIZE size = 0; size < needed; size++) {
    int rc = sub_ctx(re, subject, G | OVF | X, "\\Uxyz", size, NULL, NULL);
    if (rc != PCRE2_ERROR_NOMEMORY || outlen != needed ||
        !untouched_from(size))
      all_ok = 0;
  }
  CHECK(all_ok);
  /* A NULL buffer with length 0 asks for the size only. */
  outlen = 0;
  CHECK(pcre2_substitute(re, (PCRE2_SPTR)subject, 6, 0, G | OVF, NULL, NULL,
                         (PCRE2_SPTR) "XYZ", 3, NULL,
                         &outlen) == PCRE2_ERROR_NOMEMORY &&
        outlen == needed);
  pcre2_code_free(re);
}

/* mod-auth-openidc's oidc_pcre_subst: a 1024-unit buffer, then on NOMEMORY
   a retry with exactly the length OVERFLOW_LENGTH reported. */
static void openidc(void) {
  pcre2_code *re = comp("^(.*)@example\\.com$", 0);
  const uint32_t options = G | OVF;
  PCRE2_SIZE len = 1024;
  PCRE2_UCHAR *output = malloc(len);
  int rc = pcre2_substitute(re, (PCRE2_SPTR) "alice@example.com", 17, 0,
                            options, 0, 0, (PCRE2_SPTR) "$1",
                            PCRE2_ZERO_TERMINATED, output, &len);
  CHECK(rc == 1 && len == 5 && memcmp(output, "alice", 6) == 0);
  free(output);
  pcre2_code_free(re);

  /* A result longer than the first buffer. */
  static char big[3000];
  memset(big, 'a', sizeof big - 1);
  re = comp("a", 0);
  len = 1024;
  output = malloc(len);
  rc = pcre2_substitute(re, (PCRE2_SPTR)big, strlen(big), 0, options, 0, 0,
                        (PCRE2_SPTR) "bb", PCRE2_ZERO_TERMINATED, output, &len);
  CHECK(rc == PCRE2_ERROR_NOMEMORY && len == 2 * strlen(big) + 1);
  free(output);
  PCRE2_SIZE cap = len;
  output = malloc(cap);
  rc = pcre2_substitute(re, (PCRE2_SPTR)big, strlen(big), 0, options, 0, 0,
                        (PCRE2_SPTR) "bb", PCRE2_ZERO_TERMINATED, output, &len);
  CHECK(rc == (int)strlen(big) && len == 2 * strlen(big) && len < cap &&
        output[0] == 'b' && output[len - 1] == 'b' && output[len] == 0);
  free(output);
  pcre2_code_free(re);
}

/* Negative: bad replacement syntax gives upstream's code and its offset in
   the replacement as the length. */
static void bad_syntax(void) {
  pcre2_code *re = comp("(a)", 0);
  struct {
    const char *replacement;
    uint32_t options;
    int rc;
    PCRE2_SIZE offset;
  } cases[] = {
      {"ab$", 0, PCRE2_ERROR_BADREPLACEMENT, 3},
      {"a${1", 0, PCRE2_ERROR_REPMISSINGBRACE, 4},
      {"a${bad", 0, PCRE2_ERROR_REPMISSINGBRACE, 6},
      {"a$bad", 0, PCRE2_ERROR_NOSUBSTRING, 5},
      {"$12", 0, PCRE2_ERROR_NOSUBSTRING, 2},
      {"$<1>", 0, PCRE2_ERROR_NOSUBSTRING, 4},
      {"${*MARKX}", 0, PCRE2_ERROR_BADREPLACEMENT, 9},
      {"${1:x}", X, PCRE2_ERROR_BADSUBSTITUTION, 4},
      {"${1:+a", X, PCRE2_ERROR_REPMISSINGBRACE, 6},
      {"x\\d", X, PCRE2_ERROR_BADREPESCAPE, 3},
      {"\\x{}", X, PCRE2_ERROR_BADREPESCAPE, 3},
      {"\\o{8}", X, PCRE2_ERROR_BADREPESCAPE, 4},
      {"\\g<1", X, PCRE2_ERROR_BADREPESCAPE, 4},
      {"\\cA\\c", X, PCRE2_ERROR_BADREPESCAPE, 5},
      {"\\400", X, PCRE2_ERROR_BADREPESCAPE, 4},
      {"${1:-\\d}", X, PCRE2_ERROR_BADREPESCAPE, 7},
      {"${1:+${1:+${1:+${1:+${1:+${1:+${1:+${1:+${1:+${1:+${1:+x}}}}}}}}}}}",
       X, PCRE2_ERROR_BADREPLACEMENT, 57},
  };
  for (size_t i = 0; i < sizeof cases / sizeof cases[0]; i++) {
    int rc = sub(re, "a", cases[i].options, cases[i].replacement);
    int ok = rc == cases[i].rc && outlen == cases[i].offset;
    if (!ok)
      printf("     %s: rc %d offset %zu\n", cases[i].replacement, rc,
             (size_t)outlen);
    CHECK(ok);
  }
  pcre2_code_free(re);

  /* Negative: invalid UTF-8 in a UTF replacement is the UTF error, with
     its offset as the match data's startchar. */
  re = comp("a", PCRE2_UTF);
  pcre2_match_data *md = pcre2_match_data_create(1, NULL);
  CHECK(sub_ctx(re, "a", 0, "x\xff", 64, md, NULL) ==
            PCRE2_ERROR_UTF8_ERR21 &&
        outlen == PCRE2_UNSET && pcre2_get_startchar(md) == 1);
  pcre2_match_data_free(md);
  pcre2_code_free(re);
}

/* Negative: argument errors. */
static void bad_args(void) {
  pcre2_code *re = comp("(a)", 0);
  outlen = 10;
  CHECK(pcre2_substitute(re, (PCRE2_SPTR) "a", 1, 2, 0, NULL, NULL,
                         (PCRE2_SPTR) "x", 1, out, &outlen) ==
            PCRE2_ERROR_BADOFFSET &&
        outlen == PCRE2_UNSET);
  outlen = 10;
  CHECK(pcre2_substitute(re, NULL, 1, 0, 0, NULL, NULL, (PCRE2_SPTR) "x", 1,
                         out, &outlen) == PCRE2_ERROR_NULL &&
        outlen == PCRE2_UNSET);
  outlen = 10;
  CHECK(pcre2_substitute(re, (PCRE2_SPTR) "a", 1, 0, 0, NULL, NULL, NULL, 1,
                         out, &outlen) == PCRE2_ERROR_NULL);
  /* Partial matching only with REPLACEMENT_ONLY. */
  outlen = 10;
  CHECK(pcre2_substitute(re, (PCRE2_SPTR) "a", 1, 0, PCRE2_PARTIAL_SOFT, NULL,
                         NULL, (PCRE2_SPTR) "x", 1, out,
                         &outlen) == PCRE2_ERROR_BADOPTION &&
        outlen == PCRE2_UNSET);
  /* MATCHED without match data. */
  CHECK(pcre2_substitute(re, (PCRE2_SPTR) "a", 1, 0, PCRE2_SUBSTITUTE_MATCHED,
                         NULL, NULL, (PCRE2_SPTR) "x", 1, out,
                         &outlen) == PCRE2_ERROR_NULL);
  /* \K that ends a match before it starts is refused. */
  pcre2_code *k = comp("a\\Kb", 0);
  CHECK(is(sub(k, "abc", 0, "X"), 1, "aXc"));
  pcre2_code_free(k);
  /* Unknown option bits reach pcre2_match. */
  CHECK(sub(re, "a", 0x80u, "x") == PCRE2_ERROR_BADOPTION);
  /* #1752: pcre2_match refuses them before it writes the caller's match
     data, which keeps the previous match's ovector, start and mark. */
  {
    pcre2_code *mk = comp("(*MARK:M)b(c)", 0);
    pcre2_match_data *pm = pcre2_match_data_create(4, NULL);
    const uint32_t bits[] = {0x40u, 0x80u, 0x08000000u};
    for (size_t i = 0; i < sizeof bits / sizeof bits[0]; i++) {
      CHECK(pcre2_match(mk, (PCRE2_SPTR) "abcd", 4, 0, 0, pm, NULL) == 2);
      outlen = sizeof out;
      CHECK(pcre2_substitute(mk, (PCRE2_SPTR) "xxbc", 4, 1, bits[i], pm, NULL,
                             (PCRE2_SPTR) "z", 1, out,
                             &outlen) == PCRE2_ERROR_BADOPTION &&
            outlen == PCRE2_UNSET);
      PCRE2_SIZE *ov = pcre2_get_ovector_pointer(pm);
      PCRE2_SPTR mark = pcre2_get_mark(pm);
      CHECK(ov[0] == 1 && ov[1] == 3 && pcre2_get_startchar(pm) == 1 &&
            mark != NULL && strcmp((const char *)mark, "M") == 0);
    }
    pcre2_match_data_free(pm);
    pcre2_code_free(mk);
  }
#ifndef UPSTREAM
  /* cg-pcre2 refuses what upstream dereferences unchecked. */
  CHECK(pcre2_substitute(re, (PCRE2_SPTR) "a", 1, 0, 0, NULL, NULL,
                         (PCRE2_SPTR) "x", 1, out, NULL) == PCRE2_ERROR_NULL);
  outlen = 10;
  CHECK(pcre2_substitute(NULL, (PCRE2_SPTR) "a", 1, 0, 0, NULL, NULL,
                         (PCRE2_SPTR) "x", 1, out,
                         &outlen) == PCRE2_ERROR_NULL &&
        outlen == 10);
  pcre2_match_data *md = pcre2_match_data_create(1, NULL);
  CHECK(pcre2_substitute((const pcre2_code *)md, (PCRE2_SPTR) "a", 1, 0, 0,
                         NULL, NULL, (PCRE2_SPTR) "x", 1, out,
                         &outlen) == PCRE2_ERROR_BADMAGIC);
  CHECK(pcre2_substitute(re, (PCRE2_SPTR) "a", 1, 0, 0,
                         (pcre2_match_data *)re, NULL, (PCRE2_SPTR) "x", 1,
                         out, &outlen) == PCRE2_ERROR_BADMAGIC);
  pcre2_match_data_free(md);
  /* A NULL buffer with a non-zero length writes nothing. */
  outlen = 100;
  CHECK(pcre2_substitute(re, (PCRE2_SPTR) "a", 1, 0, 0, NULL, NULL,
                         (PCRE2_SPTR) "x", 1, NULL,
                         &outlen) == PCRE2_ERROR_NOMEMORY);
#endif
  pcre2_code_free(re);
}

static int calls;
static int callout(pcre2_substitute_callout_block *b, void *data) {
  (void)data;
  calls++;
  if (b->version != 0 || b->oveccount != 2 || b->ovector[1] - b->ovector[0] != 1)
    return -100;
  /* Reject the second substitution, stop after the third. */
  return b->subscount == 2 ? 1 : b->subscount == 3 ? -1 : 0;
}

static PCRE2_SIZE case_callout(PCRE2_SPTR input, PCRE2_SIZE len,
                               PCRE2_UCHAR *o, PCRE2_SIZE cap, int to,
                               void *data) {
  (void)data;
  /* Upper-casing doubles each letter, so outputs grow. The input and output
     may overlap (upstream's contract), so the input is copied first. */
  unsigned char in[64];
  if (len > sizeof in) return ~(PCRE2_SIZE)0;
  memcpy(in, input, len);
  PCRE2_SIZE w = 0;
  for (PCRE2_SIZE i = 0; i < len; i++) {
    int up = to == PCRE2_SUBSTITUTE_CASE_UPPER ||
             (to == PCRE2_SUBSTITUTE_CASE_TITLE_FIRST && i == 0);
    unsigned char c = in[i];
    if (up && c >= 'a' && c <= 'z') {
      if (w < cap) o[w] = c - 32;
      w++;
      if (w < cap) o[w] = c - 32;
      w++;
    } else {
      if (!up && c >= 'A' && c <= 'Z') c += 32;
      if (w < cap) o[w] = c;
      w++;
    }
  }
  return w;
}

static void callouts(void) {
  pcre2_code *re = comp("(.)", 0);
  pcre2_match_context *mc = pcre2_match_context_create(NULL);
  CHECK(pcre2_set_substitute_callout(mc, callout, NULL) == 0);
  calls = 0;
  int rc = sub_ctx(re, "abcde", G, "<$1>", 256, NULL, mc);
  CHECK(rc == 3 && calls == 3 && outlen == strlen("<a>bcde") &&
        memcmp(out, "<a>bcde", outlen + 1) == 0);
  /* Overflowed: the callout cannot run; the length assumes the larger. */
  calls = 0;
  rc = sub_ctx(re, "abcde", G | OVF, "<$1>", 2, NULL, mc);
  CHECK(rc == PCRE2_ERROR_NOMEMORY && calls == 0 && outlen == 16 &&
        untouched_from(2));
  pcre2_set_substitute_callout(mc, NULL, NULL);

  CHECK(pcre2_set_substitute_case_callout(mc, case_callout, NULL) == 0);
  pcre2_code_free(re);
  re = comp("(\\w+) (\\w+)", 0);
  CHECK(is(sub_ctx(re, "ab cd", X, "\\U$1\\E-\\u$2-\\l\\UXy", 256, NULL, mc),
           1, "AABB-CCd-xYY"));
  /* Every short buffer still reports the right size the second time. */
  rc = sub_ctx(re, "ab cd", X | OVF, "\\U$1", 1, NULL, mc);
  CHECK(rc == PCRE2_ERROR_NOMEMORY && untouched_from(1));
  PCRE2_SIZE asked = outlen;
  rc = sub_ctx(re, "ab cd", X | OVF, "\\U$1", asked, NULL, mc);
  CHECK(rc == 1 && outlen == 4 && memcmp(out, "AABB", 5) == 0);
  pcre2_match_context_free(mc);
  pcre2_code_free(re);
}

static void matched(void) {
  pcre2_code *re = comp("(b)", 0);
  pcre2_match_data *md = pcre2_match_data_create_from_pattern(re, NULL);
  PCRE2_SPTR s = (PCRE2_SPTR) "abcb";
  CHECK(pcre2_match(re, s, 4, 0, 0, md, NULL) == 2);
  outlen = sizeof out;
  CHECK(pcre2_substitute(re, s, 4, 0, PCRE2_SUBSTITUTE_MATCHED | G, md, NULL,
                         (PCRE2_SPTR) "[$1]", 4, out, &outlen) == 2 &&
        outlen == 8 && memcmp(out, "a[b]c[b]", 9) == 0);
  /* The caller's match data is unchanged by the global matches. */
  CHECK(pcre2_get_ovector_pointer(md)[0] == 1);
  /* Negative: a different subject, offset or options. */
  PCRE2_SPTR copy = (PCRE2_SPTR) "abcb\0x";
  CHECK(pcre2_match(re, s, 4, 0, 0, md, NULL) == 2);
  outlen = sizeof out;
  CHECK(pcre2_substitute(re, copy, 4, 0, PCRE2_SUBSTITUTE_MATCHED, md, NULL,
                         (PCRE2_SPTR) "x", 1, out,
                         &outlen) == PCRE2_ERROR_DIFFSUBSSUBJECT);
  CHECK(pcre2_substitute(re, s, 4, 1, PCRE2_SUBSTITUTE_MATCHED, md, NULL,
                         (PCRE2_SPTR) "x", 1, out,
                         &outlen) == PCRE2_ERROR_DIFFSUBSOFFSET);
  CHECK(pcre2_substitute(re, s, 4, 0, PCRE2_SUBSTITUTE_MATCHED | PCRE2_NOTBOL,
                         md, NULL, (PCRE2_SPTR) "x", 1, out,
                         &outlen) == PCRE2_ERROR_DIFFSUBSOPTIONS);
  pcre2_code *other = comp("(b)", 0);
  CHECK(pcre2_substitute(other, s, 4, 0, PCRE2_SUBSTITUTE_MATCHED, md, NULL,
                         (PCRE2_SPTR) "x", 1, out,
                         &outlen) == PCRE2_ERROR_DIFFSUBSPATTERN);
  pcre2_code_free(other);
  /* A copied subject is compared by content. */
  CHECK(pcre2_match(re, s, 4, 0, PCRE2_COPY_MATCHED_SUBJECT, md, NULL) == 2);
  outlen = sizeof out;
  CHECK(pcre2_substitute(re, copy, 4, 0,
                         PCRE2_SUBSTITUTE_MATCHED | PCRE2_COPY_MATCHED_SUBJECT,
                         md, NULL, (PCRE2_SPTR) "x", 1, out, &outlen) == 1 &&
        memcmp(out, "axcb", 5) == 0);
  /* A failed match returns its code. */
  CHECK(pcre2_match(re, s, 4, 0, PCRE2_ANCHORED, md, NULL) ==
        PCRE2_ERROR_NOMATCH);
  outlen = sizeof out;
  CHECK(pcre2_substitute(re, s, 4, 0,
                         PCRE2_SUBSTITUTE_MATCHED | PCRE2_ANCHORED, md, NULL,
                         (PCRE2_SPTR) "x", 1, out, &outlen) == 0 &&
        memcmp(out, "abcb", 5) == 0);
  CHECK(pcre2_match(re, s, 4, 9, 0, md, NULL) == PCRE2_ERROR_BADOFFSET);
  CHECK(pcre2_substitute(re, s, 4, 0, PCRE2_SUBSTITUTE_MATCHED, md, NULL,
                         (PCRE2_SPTR) "x", 1, out,
                         &outlen) == PCRE2_ERROR_BADOFFSET);
  /* With the caller's match data, its return code is the result. */
  outlen = sizeof out;
  CHECK(pcre2_substitute(re, s, 4, 0, G, md, NULL, (PCRE2_SPTR) "x", 1, out,
                         &outlen) == 2);
  pcre2_match_data_free(md);
  pcre2_code_free(re);
}

static void next_match(void) {
  pcre2_code *re = comp("x*", 0);
  pcre2_match_data *md = pcre2_match_data_create_from_pattern(re, NULL);
  PCRE2_SPTR s = (PCRE2_SPTR) "axxb";
  PCRE2_SIZE start = 0, ends[8];
  uint32_t opts = 0;
  int n = 0;
  /* The documented loop: every match, empty ones once. */
  while (n < 8 && pcre2_match(re, s, 4, start, opts, md, NULL) >= 0) {
    PCRE2_SIZE *ov = pcre2_get_ovector_pointer(md);
    ends[n++] = ov[0] * 10 + ov[1];
    if (!pcre2_next_match(md, &start, &opts)) break;
  }
  CHECK(n == 4 && ends[0] == 0 && ends[1] == 13 && ends[2] == 33 &&
        ends[3] == 44);
  /* After the last empty match at the end, and after a failure: 0. */
  CHECK(pcre2_match(re, s, 4, 4, 0, md, NULL) == 1);
  start = 99, opts = 99;
  CHECK(pcre2_next_match(md, &start, &opts) == 0);
  CHECK(pcre2_match(re, s, 4, 0, PCRE2_ANCHORED | PCRE2_NOTEMPTY, md, NULL) ==
        PCRE2_ERROR_NOMATCH);
  CHECK(pcre2_next_match(md, &start, &opts) == 0);
  /* After an empty match: same place, NOTEMPTY_ATSTART. */
  CHECK(pcre2_match(re, s, 4, 0, 0, md, NULL) == 1);
  CHECK(pcre2_next_match(md, &start, &opts) == 1 && start == 0 &&
        opts == PCRE2_NOTEMPTY_ATSTART);
  pcre2_match_data_free(md);
  pcre2_code_free(re);
#ifndef UPSTREAM
  /* cg-pcre2 returns 0 for what upstream dereferences unchecked. */
  md = pcre2_match_data_create(1, NULL);
  start = 7;
  CHECK(pcre2_next_match(NULL, &start, &opts) == 0 && start == 7);
  CHECK(pcre2_next_match(md, NULL, &opts) == 0);
  CHECK(pcre2_next_match(md, &start, &opts) == 0 && start == 7);
  pcre2_match_data_free(md);
#endif
}

/* #797: pcre2_substitute reads the pattern's character tables (those
   pcre2_set_character_tables gave pcre2_compile), not the built-in block.
   The caller's block makes 0xb5 a lower-case word character whose other
   case is 0xc5; the built-in C-locale block leaves both alone. Case
   forcing reads cbits and fcc, where a group name ends reads ctypes. The
   block outlives the pattern, as upstream requires. */
static uint8_t caller_block[1088];

static void caller_tables(void) {
  const uint8_t *c_block = pcre2_maketables(NULL);
  pcre2_compile_context *cc = pcre2_compile_context_create(NULL);
  pcre2_code *def, *cal;
  int err;
  PCRE2_SIZE off;
  CHECK(c_block != NULL && cc != NULL);
  if (c_block == NULL || cc == NULL) return;
  memcpy(caller_block, c_block, sizeof caller_block);
  pcre2_maketables_free(NULL, c_block);
  caller_block[0 + 0xc5] = 0xb5;   /* lcc */
  caller_block[256 + 0xb5] = 0xc5; /* fcc */
  caller_block[256 + 0xc5] = 0xb5;
  caller_block[512 + 128 + 0xb5 / 8] |= 1u << (0xb5 % 8); /* cbits lower */
  caller_block[512 + 96 + 0xc5 / 8] |= 1u << (0xc5 % 8);  /* cbits upper */
  caller_block[512 + 160 + 0xb5 / 8] |= 1u << (0xb5 % 8); /* cbits word */
  caller_block[512 + 160 + 0xc5 / 8] |= 1u << (0xc5 % 8);
  caller_block[832 + 0xb5] |= 0x02 | 0x04 | 0x10; /* letter, lower, word */
  caller_block[832 + 0xc5] |= 0x02 | 0x10;        /* letter, word */
  CHECK(pcre2_set_character_tables(cc, caller_block) == 0);
  def = comp("(?<a>.)", 0);
  cal = pcre2_compile((PCRE2_SPTR) "(?<a>.)", PCRE2_ZERO_TERMINATED, 0, &err,
                      &off, cc);
  CHECK(cal != NULL);
  if (def != NULL && cal != NULL) {
    CHECK(is(sub(def, "\xb5\xc5", X | G, "\\U$1"), 2, "\xb5\xc5"));
    CHECK(is(sub(cal, "\xb5\xc5", X | G, "\\U$1"), 2, "\xc5\xc5"));
    CHECK(is(sub(def, "\xb5\xc5", X | G, "\\L$1"), 2, "\xb5\xc5"));
    CHECK(is(sub(cal, "\xb5\xc5", X | G, "\\L$1"), 2, "\xb5\xb5"));
    CHECK(is(sub(def, "x", 0, "$a\xb5"), 1, "x\xb5"));
    CHECK(sub(cal, "x", 0, "$a\xb5") == PCRE2_ERROR_NOSUBSTRING);
  }
  pcre2_code_free(def);
  pcre2_code_free(cal);
  pcre2_compile_context_free(cc);
}

int main(void) {
  syntax();
  options();
  sizing();
  openidc();
  bad_syntax();
  bad_args();
  callouts();
  matched();
  next_match();
  caller_tables();
  return report();
}
