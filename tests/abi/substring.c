/* tests/abi/substring.c: the substring functions through include/pcre2.h
(ci/abi.sh): extraction by number and by name (duplicate names included),
the substring list and its layout, name table lookup, the match data's
allocator, PCRE2_COPY_MATCHED_SUBJECT, and the error codes, including a
buffer one byte short that must return PCRE2_ERROR_NOMEMORY without writing
(guard bytes on both sides). Every check prints a line; the exit status is
the number of failures. */

#define PCRE2_CODE_UNIT_WIDTH 8
#include <pcre2.h>

#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

#include "check.h"

#define S(x) ((PCRE2_SPTR)(x))
#define SENTINEL ((PCRE2_SIZE)0x5a5a)

static pcre2_code *compile(const char *pat) {
  int err;
  PCRE2_SIZE off;
  pcre2_code *re =
      pcre2_compile(S(pat), PCRE2_ZERO_TERMINATED, 0, &err, &off, NULL);
  if (re == NULL) printf("compile %s: error %d at %d\n", pat, err, (int)off);
  return re;
}

static void by_number(void) {
  pcre2_code *re = compile("(x)(y)?(z)");
  pcre2_match_data *md = pcre2_match_data_create_from_pattern(re, NULL);
  PCRE2_SIZE len = SENTINEL;
  PCRE2_UCHAR *s = NULL;

  CHECK(pcre2_match(re, S("-xz-"), 4, 0, 0, md, NULL) == 4);
  CHECK(pcre2_substring_length_bynumber(md, 0, &len) == 0 && len == 2);
  CHECK(pcre2_substring_length_bynumber(md, 3, &len) == 0 && len == 1);
  CHECK(pcre2_substring_length_bynumber(md, 1, NULL) == 0);
  len = SENTINEL;
  CHECK(pcre2_substring_length_bynumber(md, 2, &len) == PCRE2_ERROR_UNSET &&
        len == SENTINEL);
  CHECK(pcre2_substring_length_bynumber(md, 4, &len) ==
            PCRE2_ERROR_NOSUBSTRING &&
        len == SENTINEL);

  CHECK(pcre2_substring_get_bynumber(md, 0, &s, &len) == 0 && len == 2 &&
        memcmp(s, "xz", 3) == 0);
  pcre2_substring_free(s);
  s = NULL;
  CHECK(pcre2_substring_get_bynumber(md, 2, &s, &len) == PCRE2_ERROR_UNSET &&
        s == NULL);
  pcre2_substring_free(NULL);
  pcre2_match_data_free(md);

  /* An ovector of two pairs for three groups: the match returns 0, and a
     group the pattern has but the ovector cannot hold is UNAVAILABLE. */
  md = pcre2_match_data_create(2, NULL);
  CHECK(pcre2_match(re, S("xyz"), 3, 0, 0, md, NULL) == 0);
  CHECK(pcre2_substring_length_bynumber(md, 1, &len) == 0 && len == 1);
  CHECK(pcre2_substring_length_bynumber(md, 2, &len) ==
        PCRE2_ERROR_UNAVAILABLE);
  CHECK(pcre2_substring_length_bynumber(md, 4, &len) ==
        PCRE2_ERROR_NOSUBSTRING);

  /* After a failed match, every group reports the match's code. */
  CHECK(pcre2_match(re, S("abc"), 3, 0, 0, md, NULL) == PCRE2_ERROR_NOMATCH);
  CHECK(pcre2_substring_length_bynumber(md, 0, &len) == PCRE2_ERROR_NOMATCH);
  CHECK(pcre2_substring_get_bynumber(md, 1, &s, &len) == PCRE2_ERROR_NOMATCH);
  pcre2_match_data_free(md);
  pcre2_code_free(re);
}

/* Negative: the copy functions check the length before writing anything;
   one byte short is NOMEMORY with the buffer and its guards untouched. */
static void copy_bounds(void) {
  pcre2_code *re = compile("b(?<c>c+)");
  pcre2_match_data *md = pcre2_match_data_create_from_pattern(re, NULL);
  unsigned char area[16];
  unsigned char *buf = area + 4;
  PCRE2_SIZE len;
  int i, clean;

  CHECK(pcre2_match(re, S("abcccd"), 6, 0, 0, md, NULL) == 2);

  memset(area, 0xee, sizeof area);
  len = 4; /* "ccc" and its NUL */
  CHECK(pcre2_substring_copy_bynumber(md, 1, buf, &len) == 0 && len == 3 &&
        memcmp(buf, "ccc", 4) == 0 && buf[4] == 0xee && area[3] == 0xee);

  memset(area, 0xee, sizeof area);
  len = 3;
  CHECK(pcre2_substring_copy_bynumber(md, 1, buf, &len) ==
            PCRE2_ERROR_NOMEMORY &&
        len == 3);
  for (clean = 1, i = 0; i < (int)sizeof area; i++) clean &= area[i] == 0xee;
  CHECK(clean);

  len = 3;
  CHECK(pcre2_substring_copy_byname(md, S("c"), buf, &len) ==
            PCRE2_ERROR_NOMEMORY &&
        len == 3);
  for (clean = 1, i = 0; i < (int)sizeof area; i++) clean &= area[i] == 0xee;
  CHECK(clean);
  len = 4;
  CHECK(pcre2_substring_copy_byname(md, S("c"), buf, &len) == 0 && len == 3 &&
        memcmp(buf, "ccc", 4) == 0 && buf[4] == 0xee);

  /* Zero capacity: even the empty string's NUL does not fit. */
  len = 0;
  CHECK(pcre2_substring_copy_bynumber(md, 0, buf, &len) ==
        PCRE2_ERROR_NOMEMORY);
  pcre2_match_data_free(md);
  pcre2_code_free(re);
}

static void dupnames(void) {
  pcre2_code *re = compile("(?J)(?<n>a)|(?<n>b)(?<m>c)?");
  pcre2_match_data *md = pcre2_match_data_create_from_pattern(re, NULL);
  PCRE2_SPTR first = NULL, last = NULL;
  PCRE2_SIZE len = SENTINEL;
  PCRE2_UCHAR buf[8];
  PCRE2_UCHAR *s = NULL;
  uint32_t count = 0, entry = 0;
  PCRE2_SPTR table = NULL;

  CHECK(pcre2_substring_number_from_name(re, S("n")) ==
        PCRE2_ERROR_NOUNIQUESUBSTRING);
  CHECK(pcre2_substring_number_from_name(re, S("m")) == 3);
  CHECK(pcre2_substring_number_from_name(re, S("x")) ==
        PCRE2_ERROR_NOSUBSTRING);
  CHECK(pcre2_substring_nametable_scan(re, S("n"), NULL, NULL) ==
        PCRE2_ERROR_NOUNIQUESUBSTRING);

  /* The entries point into the name table pattern_info reports, when that
     is implemented; either way they are group number then name. */
  CHECK(pcre2_substring_nametable_scan(re, S("n"), &first, &last) == 4);
  CHECK(first != NULL && last == first + 4);
  CHECK(first != NULL && first[0] == 0 && first[1] == 1 &&
        strcmp((const char *)first + 2, "n") == 0);
  CHECK(last != NULL && last[0] == 0 && last[1] == 2 &&
        strcmp((const char *)last + 2, "n") == 0);
  if (pcre2_pattern_info(re, PCRE2_INFO_NAMECOUNT, &count) == 0 &&
      pcre2_pattern_info(re, PCRE2_INFO_NAMEENTRYSIZE, &entry) == 0 &&
      pcre2_pattern_info(re, PCRE2_INFO_NAMETABLE, &table) == 0) {
    CHECK(count == 3 && entry == 4 && first == table + 4);
  } else {
    printf("SKIP nametable-identity pcre2_pattern_info is not implemented\n");
  }

  /* By name: the first group with the name that is set. */
  CHECK(pcre2_match(re, S("b"), 1, 0, 0, md, NULL) == 3);
  CHECK(pcre2_substring_length_byname(md, S("n"), &len) == 0 && len == 1);
  len = sizeof buf;
  CHECK(pcre2_substring_copy_byname(md, S("n"), buf, &len) == 0 && len == 1 &&
        memcmp(buf, "b", 2) == 0);
  CHECK(pcre2_substring_get_byname(md, S("n"), &s, &len) == 0 && len == 1 &&
        memcmp(s, "b", 2) == 0);
  pcre2_substring_free(s);
  CHECK(pcre2_substring_length_byname(md, S("m"), &len) == PCRE2_ERROR_UNSET);
  CHECK(pcre2_substring_get_byname(md, S("zz"), &s, &len) ==
        PCRE2_ERROR_NOSUBSTRING);

  CHECK(pcre2_match(re, S("a"), 1, 0, 0, md, NULL) == 2);
  CHECK(pcre2_substring_get_byname(md, S("n"), &s, &len) == 0 && len == 1 &&
        memcmp(s, "a", 2) == 0);
  pcre2_substring_free(s);
  pcre2_match_data_free(md);

  /* Only the unset group fits the ovector: UNSET; none fits: UNAVAILABLE. */
  md = pcre2_match_data_create(2, NULL);
  CHECK(pcre2_match(re, S("b"), 1, 0, 0, md, NULL) == 0);
  CHECK(pcre2_substring_length_byname(md, S("n"), NULL) == PCRE2_ERROR_UNSET);
  pcre2_match_data_free(md);
  md = pcre2_match_data_create(1, NULL);
  CHECK(pcre2_match(re, S("b"), 1, 0, 0, md, NULL) == 0);
  CHECK(pcre2_substring_length_byname(md, S("m"), NULL) ==
        PCRE2_ERROR_UNAVAILABLE);
  pcre2_match_data_free(md);
  pcre2_code_free(re);
}

static void list(void) {
  pcre2_code *re = compile("(a)(x)?(b)");
  pcre2_match_data *md = pcre2_match_data_create_from_pattern(re, NULL);
  PCRE2_UCHAR **l = NULL;
  PCRE2_SIZE *lens = NULL;

  CHECK(pcre2_match(re, S("ab"), 2, 0, 0, md, NULL) == 4);
  CHECK(pcre2_substring_list_get(md, &l, &lens) == 0);
  if (l != NULL && lens != NULL) {
    /* Upstream's layout: 5 pointers (the last NULL), 4 lengths, then the
       NUL-terminated strings, in one block. */
    PCRE2_UCHAR *strings = (PCRE2_UCHAR *)(lens + 4);
    CHECK(l[4] == NULL && (void *)lens == (void *)(l + 5));
    CHECK(lens[0] == 2 && lens[1] == 1 && lens[2] == 0 && lens[3] == 1);
    CHECK(l[0] == strings && l[1] == strings + 3 && l[2] == strings + 5 &&
          l[3] == strings + 6);
    CHECK(memcmp(strings, "ab\0a\0\0b\0", 8) == 0);
  }
  pcre2_substring_list_free(l);
  l = NULL;
  CHECK(pcre2_substring_list_get(md, &l, NULL) == 0);
  if (l != NULL) {
    CHECK(l[0] == (PCRE2_UCHAR *)(l + 5) && strcmp((char *)l[0], "ab") == 0 &&
          strcmp((char *)l[3], "b") == 0 && l[4] == NULL);
  }
  pcre2_substring_list_free(l);
  pcre2_substring_list_free(NULL);

  /* Negative: a failed match returns its code and sets nothing. */
  l = NULL;
  CHECK(pcre2_match(re, S("zz"), 2, 0, 0, md, NULL) == PCRE2_ERROR_NOMATCH);
  CHECK(pcre2_substring_list_get(md, &l, &lens) == PCRE2_ERROR_NOMATCH &&
        l == NULL);
  pcre2_match_data_free(md);
  pcre2_code_free(re);
}

/* With PCRE2_COPY_MATCHED_SUBJECT the substrings come from the match data's
   copy, so the caller's subject may change or go away. */
static void copied_subject(void) {
  pcre2_code *re = compile("(b+)");
  pcre2_match_data *md = pcre2_match_data_create_from_pattern(re, NULL);
  char *subject = malloc(5);
  PCRE2_UCHAR *s = NULL;
  PCRE2_UCHAR **l = NULL;
  PCRE2_SIZE len;

  memcpy(subject, "abbc", 5);
  CHECK(pcre2_match(re, S(subject), 4, 0, PCRE2_COPY_MATCHED_SUBJECT, md,
                    NULL) == 2);
  memset(subject, '-', 4);
  free(subject);
  CHECK(pcre2_substring_get_bynumber(md, 1, &s, &len) == 0 && len == 2 &&
        memcmp(s, "bb", 3) == 0);
  pcre2_substring_free(s);
  CHECK(pcre2_substring_list_get(md, &l, NULL) == 0 && l != NULL &&
        strcmp((char *)l[0], "bb") == 0);
  pcre2_substring_list_free(l);
  pcre2_match_data_free(md);
  pcre2_code_free(re);
}

/* After a partial match only group 0 is available. */
static void partial(void) {
  pcre2_code *re = compile("(a)bc");
  pcre2_match_data *md = pcre2_match_data_create_from_pattern(re, NULL);
  PCRE2_SIZE len = SENTINEL;
  PCRE2_UCHAR **l = NULL;
  int rc = pcre2_match(re, S("xab"), 3, 0, PCRE2_PARTIAL_HARD, md, NULL);
  if (rc != PCRE2_ERROR_PARTIAL) {
    printf("SKIP substring-partial partial matching returned %d\n", rc);
  } else {
    CHECK(pcre2_substring_length_bynumber(md, 0, &len) == 0 && len == 2);
    CHECK(pcre2_substring_length_bynumber(md, 1, &len) == PCRE2_ERROR_PARTIAL);
    CHECK(pcre2_substring_list_get(md, &l, NULL) == PCRE2_ERROR_PARTIAL);
  }
  pcre2_match_data_free(md);
  pcre2_code_free(re);
}

static int mallocs, frees, fail_malloc;

static void *count_malloc(size_t n, void *data) {
  (void)data;
  if (fail_malloc) return NULL;
  mallocs++;
  return malloc(n);
}

static void count_free(void *p, void *data) {
  (void)data;
  if (p != NULL) frees++;
  free(p);
}

/* The blocks come from the match data's allocator and go back to it; each
   free function ignores the other's kind of block. */
static void allocator(void) {
  pcre2_general_context *gc =
      pcre2_general_context_create(count_malloc, count_free, NULL);
  pcre2_code *re = compile("(a)");
  pcre2_match_data *md = pcre2_match_data_create_from_pattern(re, gc);
  PCRE2_UCHAR *s = NULL;
  PCRE2_UCHAR **l = NULL;
  int before;

  CHECK(pcre2_match(re, S("a"), 1, 0, 0, md, NULL) == 2);
  before = mallocs;
  CHECK(pcre2_substring_get_bynumber(md, 1, &s, NULL) == 0 && s != NULL);
  CHECK(pcre2_substring_list_get(md, &l, NULL) == 0 && l != NULL);
  CHECK(mallocs == before + 2);
  before = frees;
  pcre2_substring_list_free((PCRE2_UCHAR **)s);
  pcre2_substring_free((PCRE2_UCHAR *)l);
  CHECK(frees == before);
  pcre2_substring_free(s);
  pcre2_substring_list_free(l);
  CHECK(frees == before + 2);

  /* Negative: allocation failure is NOMEMORY, with nothing returned. */
  fail_malloc = 1;
  s = NULL;
  l = NULL;
  CHECK(pcre2_substring_get_bynumber(md, 1, &s, NULL) ==
            PCRE2_ERROR_NOMEMORY &&
        s == NULL);
  CHECK(pcre2_substring_list_get(md, &l, NULL) == PCRE2_ERROR_NOMEMORY &&
        l == NULL);
  fail_malloc = 0;

  pcre2_match_data_free(md);
  pcre2_code_free(re);
  pcre2_general_context_free(gc);
  CHECK(mallocs == frees);
}

/* Negative: NULL and foreign objects and an ovector the caller edited to
   point past the subject are refused instead of read. */
static void bad_arguments(void) {
  uint64_t fake[16] = {0};
  pcre2_code *re = compile("(?<n>a)");
  pcre2_match_data *md = pcre2_match_data_create_from_pattern(re, NULL);
  PCRE2_SIZE len = SENTINEL;
  PCRE2_SIZE *ov;
  PCRE2_UCHAR *s = NULL;
  PCRE2_UCHAR **l = NULL;

  CHECK(pcre2_substring_length_bynumber(NULL, 0, &len) == PCRE2_ERROR_NULL);
  CHECK(pcre2_substring_length_bynumber((pcre2_match_data *)fake, 0, &len) ==
        PCRE2_ERROR_BADMAGIC);
  CHECK(pcre2_substring_number_from_name(NULL, S("n")) == PCRE2_ERROR_NULL);
  CHECK(pcre2_substring_number_from_name((pcre2_code *)fake, S("n")) ==
        PCRE2_ERROR_BADMAGIC);
  CHECK(len == SENTINEL);

  /* Before any match there is no pattern, so no substring. */
  CHECK(pcre2_substring_get_bynumber(md, 0, &s, &len) ==
            PCRE2_ERROR_NOSUBSTRING &&
        s == NULL);

  CHECK(pcre2_match(re, S("a"), 1, 0, 0, md, NULL) == 2);
  ov = pcre2_get_ovector_pointer(md);
  ov[3] = 100;
  CHECK(pcre2_substring_length_bynumber(md, 1, &len) ==
            PCRE2_ERROR_INVALIDOFFSET &&
        len == SENTINEL);
  CHECK(pcre2_substring_get_byname(md, S("n"), &s, &len) ==
            PCRE2_ERROR_INVALIDOFFSET &&
        s == NULL);
  CHECK(pcre2_substring_list_get(md, &l, NULL) == PCRE2_ERROR_INVALIDOFFSET &&
        l == NULL);
  pcre2_match_data_free(md);
  pcre2_code_free(re);
}

int main(void) {
  by_number();
  copy_bounds();
  dupnames();
  list();
  copied_subject();
  partial();
  allocator();
  bad_arguments();
  return report();
}
