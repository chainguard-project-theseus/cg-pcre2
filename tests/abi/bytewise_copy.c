/* tests/abi/bytewise_copy.c: a pcre2_code copied byte by byte, as varnish
does (ci/abi.sh, design 5.3, #224).

varnish's VRE_export (lib/libvinyl/vre.c, 9.1.0) reads PCRE2_INFO_SIZE,
mallocs a struct vre header plus that many bytes, memcpys the code after
the header and frees the original with pcre2_code_free. Its ban code
copies that lump again and later matches the copy; copies are released
with plain free().

1. VRE_export: the copy matches after the original is freed, through
   pcre2_match, pcre2_jit_match (the original was JIT-compiled) and
   pcre2_match_data_create_from_pattern; pcre2_pattern_info answers from
   it, and its name table pointer points into the copy.
2. A copy of the copy, made after the first copy is freed with free(),
   still matches; pcre2_code_copy of it gives a code pcre2_code_free
   releases.
3. A copy placed against an unreadable guard page matches without a
   fault: nothing reads past PCRE2_INFO_SIZE bytes.
4. Negative: a copy with a corrupt byte in its pattern is refused with
   PCRE2_ERROR_BADDATA, one without its magic word with
   PCRE2_ERROR_BADMAGIC, and one whose length field claims more bytes
   (against the guard page) with PCRE2_ERROR_BADDATA, without a fault.
5. 600 patterns, each compiled, exported and freed, then all matched:
   more copies than cg-pcre2's copy cache holds.
6. Two compiles of the same pattern export identical bytes, as on
   libpcre2: varnish drops a duplicate ban by memcmp of the copies.

Every check prints a line; the exit status is the number of failures. */

#define _GNU_SOURCE
#define PCRE2_CODE_UNIT_WIDTH 8
#include <pcre2.h>

#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <sys/mman.h>
#include <unistd.h>

#include "check.h"

/* varnish's struct vre: what VRE_export puts before the code. */
struct vre {
  unsigned magic;
  pcre2_code *re;
  pcre2_match_context *re_ctx;
};

/* Offset of the block length in cg-pcre2's code header (code.rs: magic,
   tail hash, malloc, free, data, jit modes and version, then len). */
#define LEN_AT (6 * 8)

static pcre2_code *compile(const char *pattern) {
  int rc;
  PCRE2_SIZE off;
  pcre2_code *re = pcre2_compile((PCRE2_SPTR)pattern, PCRE2_ZERO_TERMINATED,
                                 0, &rc, &off, NULL);
  if (re == NULL) {
    printf("FAIL compile %s: %d\n", pattern, rc);
    exit(1);
  }
  return re;
}

/* VRE_export: a malloc'd struct vre followed by a bytewise copy of the
   code; *sz gets the whole lump's size. The original is then freed, as
   varnish's ban builder does. */
static struct vre *export_and_free(pcre2_code *re, size_t *sz) {
  struct vre *exp;
  if (pcre2_pattern_info(re, PCRE2_INFO_SIZE, sz) != 0) return NULL;
  exp = malloc(sizeof(*exp) + *sz);
  if (exp == NULL) return NULL;
  memset(exp, 0, sizeof(*exp));
  exp->magic = 0xe83097dc;
  memcpy(exp + 1, re, *sz);
  *sz += sizeof(*exp);
  pcre2_code_free(re);
  return exp;
}

static const pcre2_code *unpack(const struct vre *v) {
  return (const pcre2_code *)(const void *)(v + 1);
}

/* pcre2_match of `re` on `s` with match data from the pattern; the return
   code, and the first pair in ov. */
static int run(const pcre2_code *re, const char *s, PCRE2_SIZE ov[2]) {
  pcre2_match_data *md = pcre2_match_data_create_from_pattern(re, NULL);
  int rc;
  if (md == NULL) return -999;
  rc = pcre2_match(re, (PCRE2_SPTR)s, strlen(s), 0, 0, md, NULL);
  if (ov != NULL) {
    ov[0] = pcre2_get_ovector_pointer(md)[0];
    ov[1] = pcre2_get_ovector_pointer(md)[1];
  }
  pcre2_match_data_free(md);
  return rc;
}

/* pcre2_match's return code for `re` on `s`, with match data that does
   not depend on `re`. */
static int run_rc(const pcre2_code *re, const char *s) {
  pcre2_match_data *md = pcre2_match_data_create(4, NULL);
  int rc = pcre2_match(re, (PCRE2_SPTR)s, strlen(s), 0, 0, md, NULL);
  pcre2_match_data_free(md);
  return rc;
}

static void export_and_match(void) {
  size_t sz, info_size = 0, lump2_size;
  uint32_t n = 0;
  PCRE2_SIZE ov[2];
  PCRE2_SPTR table = NULL;
  pcre2_match_data *md;
  struct vre *exp, *exp2;
  const pcre2_code *copy;
  pcre2_code *re = compile("x(?<name>fo+)");
  pcre2_code *again;

  CHECK(pcre2_jit_compile(re, PCRE2_JIT_COMPLETE) == 0);
  exp = export_and_free(re, &sz);
  CHECK(exp != NULL);
  if (exp == NULL) return;
  copy = unpack(exp);
  CHECK(run(copy, "axfoo", ov) == 2 && ov[0] == 1 && ov[1] == 5);
  CHECK(run(copy, "bar", NULL) == PCRE2_ERROR_NOMATCH);
  md = pcre2_match_data_create_from_pattern(copy, NULL);
  CHECK(pcre2_get_ovector_count(md) == 2);
  CHECK(pcre2_jit_match(copy, (PCRE2_SPTR) "xfo", 3, 0, 0, md, NULL) == 2);
  pcre2_match_data_free(md);
  CHECK(pcre2_pattern_info(copy, PCRE2_INFO_CAPTURECOUNT, &n) == 0 && n == 1);
  CHECK(pcre2_pattern_info(copy, PCRE2_INFO_SIZE, &info_size) == 0 &&
        info_size + sizeof(struct vre) == sz);
  CHECK(pcre2_pattern_info(copy, PCRE2_INFO_NAMETABLE, &table) == 0);
  CHECK(table > (PCRE2_SPTR)copy && table < (PCRE2_SPTR)copy + info_size);
  CHECK(table != NULL && strcmp((const char *)table + 2, "name") == 0);
  CHECK(pcre2_substring_number_from_name(copy, (PCRE2_SPTR) "name") == 1);

  /* The ban lump is copied once more; the first copy goes with free(). */
  lump2_size = sz;
  exp2 = malloc(lump2_size);
  memcpy(exp2, exp, lump2_size);
  free(exp);
  copy = unpack(exp2);
  CHECK(run(copy, "xfoooo", ov) == 2 && ov[0] == 0 && ov[1] == 6);
  again = pcre2_code_copy(copy);
  CHECK(again != NULL && run(again, "xfo", NULL) == 2);
  pcre2_code_free(again);
  CHECK(run(copy, "xf", NULL) == PCRE2_ERROR_NOMATCH);
  free(exp2);
}

/* A two-page mapping whose second page is unreadable; `len` bytes placed
   to end exactly at the guard. */
static unsigned char *guard_page;
static size_t page;

static unsigned char *against_guard(const void *bytes, size_t len) {
  /* Keep the copy 8-byte aligned, as malloc's blocks are. */
  unsigned char *at = guard_page + page - ((len + 7) & ~(size_t)7);
  memcpy(at, bytes, len);
  return at;
}

static void guard_and_corrupt(void) {
  size_t sz, len;
  struct vre *exp;
  unsigned char *bytes, *at;
  pcre2_code *re = compile("a(b|c)+d");

  page = (size_t)sysconf(_SC_PAGESIZE);
  guard_page = mmap(NULL, 2 * page, PROT_READ | PROT_WRITE,
                    MAP_PRIVATE | MAP_ANONYMOUS, -1, 0);
  CHECK(guard_page != MAP_FAILED);
  if (guard_page == MAP_FAILED) return;
  CHECK(mprotect(guard_page + page, page, PROT_NONE) == 0);
  exp = export_and_free(re, &sz);
  if (exp == NULL) return;
  len = sz - sizeof(struct vre);
  bytes = (unsigned char *)(exp + 1);

  at = against_guard(bytes, len);
  CHECK(run((const pcre2_code *)(void *)at, "xabcbd", NULL) == 2);

  /* A corrupt byte in the pattern (the last byte of the block). */
  at = against_guard(bytes, len);
  at[len - 1] ^= 0x20;
  CHECK(run_rc((const pcre2_code *)(void *)at, "abd") == PCRE2_ERROR_BADDATA);
  CHECK(pcre2_code_copy((const pcre2_code *)(void *)at) == NULL);

  /* No magic word. */
  at = against_guard(bytes, len);
  at[0] ^= 1;
  CHECK(run_rc((const pcre2_code *)(void *)at, "abd") == PCRE2_ERROR_BADMAGIC);

  /* A length field that claims more bytes than there are. */
  at = against_guard(bytes, len);
  at[LEN_AT + 1] ^= 0x10;
  CHECK(run_rc((const pcre2_code *)(void *)at, "abd") == PCRE2_ERROR_BADDATA);
  {
    size_t info = 0;
    CHECK(pcre2_pattern_info((const pcre2_code *)(void *)at, PCRE2_INFO_SIZE,
                             &info) == PCRE2_ERROR_BADDATA);
  }
  /* A corrupt copy is not freed with the allocator its header names. */
  pcre2_code_free((pcre2_code *)(void *)at);

  free(exp);
  munmap(guard_page, 2 * page);
}

#define MANY 600

static void many_patterns(void) {
  static struct vre *lumps[MANY];
  char pattern[32], subject[32];
  size_t sz;
  int i, ok = 1;
  for (i = 0; i < MANY; i++) {
    snprintf(pattern, sizeof pattern, "^p%d(x+)$", i);
    lumps[i] = export_and_free(compile(pattern), &sz);
    if (lumps[i] == NULL) ok = 0;
  }
  CHECK(ok);
  for (i = 0; ok && i < MANY; i++) {
    snprintf(subject, sizeof subject, "p%dxx", i);
    if (run(unpack(lumps[i]), subject, NULL) != 2) ok = 0;
    snprintf(subject, sizeof subject, "p%dxx", (i + 1) % MANY);
    if (run(unpack(lumps[i]), subject, NULL) != PCRE2_ERROR_NOMATCH) ok = 0;
  }
  CHECK(ok);
  for (i = 0; i < MANY; i++) free(lumps[i]);
}

static void same_bytes(void) {
  size_t sa, sb, sc;
  struct vre *a = export_and_free(compile("FOO"), &sa);
  struct vre *b = export_and_free(compile("FOO"), &sb);
  struct vre *c = export_and_free(compile("FOP"), &sc);
  CHECK(a != NULL && b != NULL && c != NULL);
  if (a == NULL || b == NULL || c == NULL) return;
  CHECK(sa == sb && memcmp(a, b, sa) == 0);
  CHECK(sa == sc && memcmp(a, c, sa) != 0);
  free(a);
  free(b);
  free(c);
}

int main(void) {
  export_and_match();
  same_bytes();
  guard_and_corrupt();
  many_patterns();
  return report();
}
