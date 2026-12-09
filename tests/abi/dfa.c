/* tests/abi/dfa.c: pcre2_dfa_match through include/pcre2.h (ci/abi.sh):
glib's g_regex_match_all call sequence (grow the workspace on
PCRE2_ERROR_DFA_WSSIZE and the ovector on a 0 return, then move on from the
end of the longest match), partial matching with a restart, the substring
functions after a DFA match, and the argument checks, each of which must
return upstream's code and write nothing it should not. Every check prints
a line; the exit status is the number of failures. */

#define PCRE2_CODE_UNIT_WIDTH 8
#include <pcre2.h>

#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

#include "check.h"

#define SENTINEL ((PCRE2_SIZE)0x5a5a)

static pcre2_code *compile(const char *pattern, uint32_t options) {
  int err;
  PCRE2_SIZE off;
  pcre2_code *re = pcre2_compile((PCRE2_SPTR)pattern, PCRE2_ZERO_TERMINATED,
                                 options, &err, &off, NULL);
  if (re == NULL) printf("note: %s does not compile (%d)\n", pattern, err);
  return re;
}

/* g_regex_match_all_full and g_match_info_next for a match-all: one
   pcre2_dfa_match per position, growing the workspace and the ovector as
   glib does, then the next search from the end of the longest match. The
   matches found at each position are appended to out as "s-e," pairs. */
static int match_all(pcre2_code *re, const char *subject, char *out,
                     size_t outlen, int *grows) {
  PCRE2_SIZE len = strlen(subject), pos = 0;
  uint32_t n_offsets = 1;
  size_t n_workspace = 20;
  int *workspace = malloc(n_workspace * sizeof(int));
  pcre2_match_data *md = pcre2_match_data_create(n_offsets, NULL);
  int rc = 0;
  out[0] = 0;
  *grows = 0;
  while (pos <= len) {
    rc = pcre2_dfa_match(re, (PCRE2_SPTR)subject, len, pos, 0, md, NULL,
                         workspace, n_workspace);
    if (rc == PCRE2_ERROR_DFA_WSSIZE) {
      n_workspace *= 2;
      workspace = realloc(workspace, n_workspace * sizeof(int));
      (*grows)++;
      continue;
    }
    if (rc == 0) {
      n_offsets *= 2;
      pcre2_match_data_free(md);
      md = pcre2_match_data_create(n_offsets, NULL);
      (*grows)++;
      continue;
    }
    if (rc < 0) break;
    PCRE2_SIZE *ov = pcre2_get_ovector_pointer(md);
    for (int i = 0; i < rc; i++) {
      size_t used = strlen(out);
      snprintf(out + used, outlen - used, "%zu-%zu,", (size_t)ov[2 * i],
               (size_t)ov[2 * i + 1]);
    }
    if (ov[1] == ov[0]) {
      pos = ov[1] + 1;
    } else {
      pos = ov[1];
    }
  }
  pcre2_match_data_free(md);
  free(workspace);
  return rc;
}

static void glib_match_all(void) {
  char out[512];
  int grows;
  pcre2_code *re = compile("<.*>", 0);
  CHECK(re != NULL);
  /* glib's documented example: all of "<a> <b> <c>" matches at 0, longest
     first. The tiny starting workspace and one-pair ovector must grow. */
  int rc = match_all(re, "<a> <b> <c>", out, sizeof out, &grows);
  CHECK(rc == PCRE2_ERROR_NOMATCH);
  CHECK(strcmp(out, "0-11,0-7,0-3,") == 0);
  printf("note: %d workspace/ovector grows; matches %s\n", grows, out);
  CHECK(grows >= 2);
  pcre2_code_free(re);

  re = compile("a(b|bc)d?", PCRE2_NO_AUTO_POSSESS);
  CHECK(re != NULL);
  rc = match_all(re, "xabcd abd", out, sizeof out, &grows);
  CHECK(rc == PCRE2_ERROR_NOMATCH);
  CHECK(strcmp(out, "1-5,1-4,1-3,6-9,6-8,") == 0);
  pcre2_code_free(re);

  /* Upstream auto-possessifies each copy of a repeated group on its own
     (#2469): only the last copy's a? reaches the end of the pattern, so
     no empty match is listed beside a longer one. */
  re = compile("(?:a?){2}", 0);
  CHECK(re != NULL);
  rc = match_all(re, "a aa", out, sizeof out, &grows);
  CHECK(rc == 1); /* the empty match at the end */
  CHECK(strcmp(out, "0-1,1-1,2-4,2-3,4-4,") == 0);
  printf("note: (?:a?){2} matches %s\n", out);
  pcre2_code_free(re);
}

static void partial_and_restart(void) {
  pcre2_code *re = compile("^abcdef", 0);
  pcre2_match_data *md = pcre2_match_data_create(4, NULL);
  int ws[1000];
  CHECK(re != NULL && md != NULL);
  int rc = pcre2_dfa_match(re, (PCRE2_SPTR) "abc", 3, 0, PCRE2_PARTIAL_SOFT,
                           md, NULL, ws, 1000);
  PCRE2_SIZE *ov = pcre2_get_ovector_pointer(md);
  CHECK(rc == PCRE2_ERROR_PARTIAL && ov[0] == 0 && ov[1] == 3);
  rc = pcre2_dfa_match(re, (PCRE2_SPTR) "def", 3, 0, PCRE2_DFA_RESTART, md,
                       NULL, ws, 1000);
  CHECK(rc == 1 && ov[0] == 0 && ov[1] == 3);

  /* Negative: a restart with a workspace that holds no saved states. */
  ws[0] = -1;
  rc = pcre2_dfa_match(re, (PCRE2_SPTR) "def", 3, 0, PCRE2_DFA_RESTART, md,
                       NULL, ws, 1000);
  CHECK(rc == PCRE2_ERROR_DFA_BADRESTART);
  /* Negative: saved states that are not this pattern's are refused. */
  rc = pcre2_dfa_match(re, (PCRE2_SPTR) "abc", 3, 0, PCRE2_PARTIAL_SOFT, md,
                       NULL, ws, 1000);
  CHECK(rc == PCRE2_ERROR_PARTIAL);
  for (int i = 2; i < 1000; i++) ws[i] = 0x7fffffff;
  rc = pcre2_dfa_match(re, (PCRE2_SPTR) "def", 3, 0, PCRE2_DFA_RESTART, md,
                       NULL, ws, 1000);
  CHECK(rc == PCRE2_ERROR_DFA_BADRESTART);

  /* DFA_SHORTEST stops at the first match. */
  pcre2_code *any = compile("a+", PCRE2_NO_AUTO_POSSESS);
  rc = pcre2_dfa_match(any, (PCRE2_SPTR) "xaaa", 4, 0, PCRE2_DFA_SHORTEST, md,
                       NULL, ws, 1000);
  CHECK(rc == 1 && ov[0] == 1 && ov[1] == 2);
  CHECK(pcre2_get_startchar(md) == 1);
  rc = pcre2_dfa_match(any, (PCRE2_SPTR) "xaaa", 4, 0, 0, md, NULL, ws, 1000);
  CHECK(rc == 3 && ov[0] == 1 && ov[1] == 4 && ov[2] == 1 && ov[3] == 3);
  pcre2_code_free(any);
  pcre2_match_data_free(md);
  pcre2_code_free(re);
}

static void argument_checks(void) {
  pcre2_code *re = compile("abc", 0);
  pcre2_match_data *md = pcre2_match_data_create(2, NULL);
  int ws[100];
  PCRE2_SPTR s = (PCRE2_SPTR) "abc";
  PCRE2_SIZE *ov = pcre2_get_ovector_pointer(md);
  ov[0] = ov[1] = ov[2] = ov[3] = SENTINEL;

  /* Negative: upstream's checks, in its order. */
  CHECK(pcre2_dfa_match(re, s, 3, 0, 0, NULL, NULL, ws, 100) ==
        PCRE2_ERROR_NULL);
  CHECK(pcre2_dfa_match(NULL, s, 3, 0, 0, md, NULL, ws, 100) ==
        PCRE2_ERROR_NULL);
  CHECK(pcre2_dfa_match(re, NULL, 3, 0, 0, md, NULL, ws, 100) ==
        PCRE2_ERROR_NULL);
  CHECK(pcre2_dfa_match(re, s, 3, 0, 0, md, NULL, NULL, 100) ==
        PCRE2_ERROR_NULL);
  CHECK(pcre2_dfa_match(re, s, 3, 0, PCRE2_NO_JIT, md, NULL, ws, 100) ==
        PCRE2_ERROR_BADOPTION);
  /* A tiny workspace, reported before a bad start offset. */
  CHECK(pcre2_dfa_match(re, s, 3, 9, 0, md, NULL, ws, 19) ==
        PCRE2_ERROR_DFA_WSSIZE);
  CHECK(pcre2_dfa_match(re, s, 3, 9, 0, md, NULL, ws, 20) ==
        PCRE2_ERROR_BADOFFSET);
  CHECK(pcre2_dfa_match(re, s, 3, 0, PCRE2_PARTIAL_HARD | PCRE2_ENDANCHORED,
                        md, NULL, ws, 100) == PCRE2_ERROR_BADOPTION);
  CHECK(ov[0] == SENTINEL && ov[1] == SENTINEL && ov[2] == SENTINEL &&
        ov[3] == SENTINEL);
  /* NULL with length 0 is the empty subject. */
  CHECK(pcre2_dfa_match(re, NULL, 0, 0, 0, md, NULL, ws, 100) ==
        PCRE2_ERROR_NOMATCH);
  CHECK(pcre2_dfa_match(re, (PCRE2_SPTR) "xabc", PCRE2_ZERO_TERMINATED, 0, 0,
                        md, NULL, ws, 100) == 1 &&
        ov[0] == 1 && ov[1] == 4);
  pcre2_code_free(re);

  /* Negative: MATCH_INVALID_UTF is not supported by the DFA. */
  re = compile("abc", PCRE2_MATCH_INVALID_UTF);
  CHECK(pcre2_dfa_match(re, s, 3, 0, 0, md, NULL, ws, 100) ==
        PCRE2_ERROR_DFA_UINVALID_UTF);
  pcre2_code_free(re);

  /* Negative: invalid UTF-8 in the subject. */
  re = compile("a", PCRE2_UTF);
  CHECK(pcre2_dfa_match(re, (PCRE2_SPTR) "xa\xff", 3, 0, 0, md, NULL, ws,
                        100) == PCRE2_ERROR_UTF8_ERR21 &&
        pcre2_get_startchar(md) == 2);
  pcre2_code_free(re);
  pcre2_match_data_free(md);
}

static void unsupported_items(void) {
  pcre2_match_data *md = pcre2_match_data_create(2, NULL);
  int ws[100];
  PCRE2_UCHAR msg[128];

  /* Negative: \K is an item the DFA cannot run. */
  pcre2_code *re = compile("abc\\K123", 0);
  CHECK(re != NULL);
  CHECK(pcre2_dfa_match(re, (PCRE2_SPTR) "xyzabc123", 9, 0, 0, md, NULL, ws,
                        100) == PCRE2_ERROR_DFA_UITEM);
  CHECK(pcre2_get_error_message(PCRE2_ERROR_DFA_UITEM, msg, sizeof msg) > 0 &&
        strcmp((char *)msg, "pattern contains an item that is not supported "
                            "for DFA matching") == 0);
  pcre2_code_free(re);

  /* Negative: so is a backreference. */
  re = compile("(a)\\1", 0);
  if (re == NULL) {
    printf("SKIP dfa-backref the compiler does not accept backreferences yet "
           "(#28)\n");
  } else {
    CHECK(pcre2_dfa_match(re, (PCRE2_SPTR) "aa", 2, 0, 0, md, NULL, ws, 100) ==
          PCRE2_ERROR_DFA_UITEM);
    pcre2_code_free(re);
  }
  pcre2_match_data_free(md);
}

/* After pcre2_dfa_match the ovector holds alternative matches, not groups
   (upstream's matchedby == PCRE2_MATCHEDBY_DFA_INTERPRETER): the by-name
   substring functions and PCRE2_SUBSTITUTE_MATCHED refuse the match data
   with PCRE2_ERROR_DFA_UFUNC and write nothing, and the by-number ones
   index the matches, unset at and above the return code. A pcre2_match on
   the same block clears the DFA mark. */
static void substrings_after_dfa(void) {
  /* No auto-possessification, so "aaa" has three matches. */
  pcre2_code *re = compile("(?<A>a+)", PCRE2_NO_AUTO_POSSESS);
  pcre2_match_data *md = pcre2_match_data_create(2, NULL);
  int ws[100];
  PCRE2_UCHAR buf[16] = "xxxx", *got = NULL;
  PCRE2_SIZE len = sizeof buf, outlen = sizeof buf;
  CHECK(re != NULL && md != NULL);

  CHECK(pcre2_dfa_match(re, (PCRE2_SPTR) "aaa", 3, 0, 0, md, NULL, ws, 100) ==
        0);
  /* Negative: the by-name functions are DFA_UFUNC, nothing written. */
  CHECK(pcre2_substring_copy_byname(md, (PCRE2_SPTR) "A", buf, &len) ==
        PCRE2_ERROR_DFA_UFUNC);
  CHECK(len == sizeof buf && buf[0] == 'x');
  CHECK(pcre2_substring_get_byname(md, (PCRE2_SPTR) "A", &got, &len) ==
        PCRE2_ERROR_DFA_UFUNC);
  CHECK(got == NULL && len == sizeof buf);
  CHECK(pcre2_substring_length_byname(md, (PCRE2_SPTR) "A", &len) ==
        PCRE2_ERROR_DFA_UFUNC);
  CHECK(len == sizeof buf);
  /* Negative: so is substituting into the DFA's match; as upstream, the
     output length is PCRE2_UNSET and the buffer untouched. */
  CHECK(pcre2_substitute(re, (PCRE2_SPTR) "aaa", 3, 0,
                         PCRE2_SUBSTITUTE_MATCHED, md, NULL,
                         (PCRE2_SPTR) "x", 1, buf, &outlen) ==
        PCRE2_ERROR_DFA_UFUNC);
  CHECK(outlen == PCRE2_UNSET && buf[0] == 'x');
  /* By number: the second-longest match, then past the ovector. */
  CHECK(pcre2_substring_copy_bynumber(md, 1, buf, &len) == 0 && len == 2 &&
        strcmp((char *)buf, "aa") == 0);
  CHECK(pcre2_substring_length_bynumber(md, 2, NULL) ==
        PCRE2_ERROR_UNAVAILABLE);

  /* One match of "a": pair 1 is unset, not group 1's "a". */
  CHECK(pcre2_dfa_match(re, (PCRE2_SPTR) "a", 1, 0, 0, md, NULL, ws, 100) ==
        1);
  len = sizeof buf;
  CHECK(pcre2_substring_copy_bynumber(md, 1, buf, &len) == PCRE2_ERROR_UNSET);

  /* pcre2_match on the same block: groups again. */
  CHECK(pcre2_match(re, (PCRE2_SPTR) "a", 1, 0, 0, md, NULL) == 2);
  len = sizeof buf;
  CHECK(pcre2_substring_copy_byname(md, (PCRE2_SPTR) "A", buf, &len) == 0 &&
        len == 1);
  outlen = sizeof buf;
  CHECK(pcre2_substitute(re, (PCRE2_SPTR) "a", 1, 0, PCRE2_SUBSTITUTE_MATCHED,
                         md, NULL, (PCRE2_SPTR) "x", 1, buf, &outlen) == 1 &&
        strcmp((char *)buf, "x") == 0);
  pcre2_match_data_free(md);
  pcre2_code_free(re);
}

int main(void) {
  glib_match_all();
  partial_and_restart();
  argument_checks();
  unsupported_items();
  substrings_after_dfa();
  return report();
}
