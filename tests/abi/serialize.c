/* tests/abi/serialize.c: pcre2_serialize_* through include/pcre2.h
(ci/abi.sh, design 6 rule 10, docs/abi-changes.md ABI-002).

1. Round trip: three codes are encoded, decoded and match exactly as the
   originals did.
2. A stream written by Wolfi's real libpcre2-8 (loaded here with dlopen
   beside cg-pcre2) is refused with PCRE2_ERROR_BADMAGIC. If that library is
   not installed, a SKIP line says so.
3. A stream truncated at every byte after its header, placed against an
   unreadable guard page with its length field set to the truncated
   length, is refused without a fault: the decoder never reads past the
   length the stream declares. (decode takes no length argument, so a
   stream must at least hold its header, as upstream's must.)
4. A code count of 2^31 is refused.
5. cg_pcre2_serialize_decode_n (ABI-035), against the same guard page, reads
   only the length it is given: the stream cut at every byte, its header
   still declaring the whole stream, and a header declaring more than the
   buffer, are refused without a fault.
6. A stream from this build whose last code's stored capture count is more
   than its pattern can hold is refused with PCRE2_ERROR_BADSERIALIZEDDATA,
   also when only the first code is asked for, and the output slots are
   left as they were; a count at the bound decodes.

Every check prints a line; the exit status is the number of failures. */

#define _GNU_SOURCE
#define PCRE2_CODE_UNIT_WIDTH 8
#include <pcre2.h>

#include <dlfcn.h>
#include <stdint.h>
#include <stdio.h>
#include <string.h>
#include <sys/mman.h>
#include <unistd.h>

#include "check.h"

/* cg-pcre2's stream header (crates/cg-pcre2/src/serialize.rs). */
#define HEADER_LEN 28
#define COUNT_AT 16
#define LENGTH_AT 20

static const char *patterns[3] = {"a(b+)c", "[0-9]+", "x|(y)z"};
static const uint32_t options[3] = {PCRE2_CASELESS, 0, PCRE2_MULTILINE};
static const char *subjects[] = {"xABbcx", "12a", "yz", "q", ""};
#define NSUBJECTS (sizeof(subjects) / sizeof(subjects[0]))

/* Runs `re` on `s`: the return code and the first three ovector pairs. */
static void run(const pcre2_code *re, const char *s, int *rc,
                PCRE2_SIZE ov[6]) {
  pcre2_match_data *md = pcre2_match_data_create(3, NULL);
  int i;
  *rc = pcre2_match(re, (PCRE2_SPTR)s, strlen(s), 0, 0, md, NULL);
  for (i = 0; i < 6; i++) ov[i] = pcre2_get_ovector_pointer(md)[i];
  pcre2_match_data_free(md);
}

static void compile_three(pcre2_code *codes[3]) {
  int i, err;
  PCRE2_SIZE off;
  for (i = 0; i < 3; i++)
    codes[i] = pcre2_compile((PCRE2_SPTR)patterns[i], PCRE2_ZERO_TERMINATED,
                             options[i], &err, &off, NULL);
}

static void put_le(uint8_t *p, uint64_t v, int n) {
  int i;
  for (i = 0; i < n; i++) p[i] = (uint8_t)(v >> (8 * i));
}

static void round_trip(uint8_t **stream, PCRE2_SIZE *size) {
  pcre2_code *codes[3], *back[3] = {NULL, NULL, NULL};
  size_t i, j;
  int same = 1;

  compile_three(codes);
  CHECK(codes[0] != NULL && codes[1] != NULL && codes[2] != NULL);
  CHECK(pcre2_serialize_encode((const pcre2_code **)codes, 3, stream, size,
                               NULL) == 3);
  CHECK(*size > HEADER_LEN && memcmp(*stream, "pcre3sz", 8) == 0);
  CHECK(pcre2_serialize_get_number_of_codes(*stream) == 3);
  CHECK(pcre2_serialize_decode(back, 3, *stream, NULL) == 3);
  for (i = 0; i < 3; i++) {
    for (j = 0; j < NSUBJECTS; j++) {
      int rc1, rc2;
      PCRE2_SIZE ov1[6], ov2[6];
      run(codes[i], subjects[j], &rc1, ov1);
      run(back[i], subjects[j], &rc2, ov2);
      if (rc1 != rc2 || (rc1 > 0 && memcmp(ov1, ov2, sizeof(ov1)) != 0)) {
        printf("  differs: /%s/ on \"%s\": %d vs %d\n", patterns[i],
               subjects[j], rc1, rc2);
        same = 0;
      }
    }
  }
  CHECK(same);
  {
    int rc;
    PCRE2_SIZE ov[6];
    run(back[0], "xABbcx", &rc, ov);
    CHECK(rc == 2 && ov[0] == 1 && ov[1] == 5 && ov[2] == 2 && ov[3] == 4);
  }
  for (i = 0; i < 3; i++) {
    pcre2_code_free(codes[i]);
    pcre2_code_free(back[i]);
  }
}

/* Negative: NULLs and bad counts, with nothing written. */
static void argument_checks(const uint8_t *stream) {
  pcre2_code *out[1] = {NULL};
  uint8_t *bytes = NULL;
  PCRE2_SIZE size = 7;
  pcre2_code *re = pcre2_compile((PCRE2_SPTR) "a", 1, 0, &(int){0},
                                 &(PCRE2_SIZE){0}, NULL);
  const pcre2_code *one[1];
  one[0] = re;
  CHECK(pcre2_serialize_encode(NULL, 1, &bytes, &size, NULL) ==
        PCRE2_ERROR_NULL);
  CHECK(pcre2_serialize_encode(one, 0, &bytes, &size, NULL) ==
        PCRE2_ERROR_BADDATA);
  CHECK(bytes == NULL && size == 7);
  CHECK(pcre2_serialize_decode(NULL, 1, stream, NULL) == PCRE2_ERROR_NULL);
  CHECK(pcre2_serialize_decode(out, 1, NULL, NULL) == PCRE2_ERROR_NULL);
  CHECK(pcre2_serialize_decode(out, 0, stream, NULL) == PCRE2_ERROR_BADDATA);
  CHECK(pcre2_serialize_get_number_of_codes(NULL) == PCRE2_ERROR_NULL);
  CHECK(out[0] == NULL);
  pcre2_serialize_free(NULL);
  pcre2_code_free(re);
}

/* Negative: truncation against a guard page, and a 2^31 code count. */
static void truncation(const uint8_t *stream, PCRE2_SIZE size) {
  long page = sysconf(_SC_PAGESIZE);
  size_t span = ((size + (size_t)page - 1) / (size_t)page) * (size_t)page;
  uint8_t *map = mmap(NULL, span + (size_t)page, PROT_READ | PROT_WRITE,
                      MAP_PRIVATE | MAP_ANONYMOUS, -1, 0);
  uint8_t *guard;
  size_t k;
  int refused = 1;
  pcre2_code *out[3] = {NULL, NULL, NULL};

  if (map == MAP_FAILED) {
    printf("FAIL mmap\n");
    failures++;
    return;
  }
  guard = map + span;
  CHECK(mprotect(guard, (size_t)page, PROT_NONE) == 0);

  /* The whole stream right against the guard page decodes. */
  memcpy(guard - size, stream, size);
  CHECK(pcre2_serialize_decode(out, 3, guard - size, NULL) == 3);
  for (k = 0; k < 3; k++) {
    pcre2_code_free(out[k]);
    out[k] = NULL;
  }

  for (k = HEADER_LEN; k < size; k++) {
    uint8_t *p = guard - k;
    int rc;
    memcpy(p, stream, k);
    put_le(p + LENGTH_AT, k, 8);
    rc = pcre2_serialize_decode(out, 3, p, NULL);
    if (rc != PCRE2_ERROR_BADSERIALIZEDDATA || out[0] != NULL) {
      printf("  prefix of %zu bytes: %d\n", k, rc);
      refused = 0;
    }
  }
  CHECK(refused);

  /* A code count of 2^31 (and of 0) is refused from the header. */
  memcpy(guard - size, stream, size);
  put_le(guard - size + COUNT_AT, 0x80000000u, 4);
  CHECK(pcre2_serialize_get_number_of_codes(guard - size) ==
        PCRE2_ERROR_BADSERIALIZEDDATA);
  CHECK(pcre2_serialize_decode(out, 3, guard - size, NULL) ==
        PCRE2_ERROR_BADSERIALIZEDDATA);
  put_le(guard - size + COUNT_AT, 0, 4);
  CHECK(pcre2_serialize_decode(out, 3, guard - size, NULL) ==
        PCRE2_ERROR_BADSERIALIZEDDATA);
  CHECK(out[0] == NULL);
  munmap(map, span + (size_t)page);
}


/* Negative: cg_pcre2_serialize_decode_n reads only the caller's bytes. The
stream sits against the guard page, its header unchanged (declaring the
whole stream); every shorter length, from 0, is refused without a fault,
and so is a header declaring a byte more, or 2^64-1, than the buffer
holds. The whole stream decodes, as does one with bytes after it. */
static void bounded(const uint8_t *stream, PCRE2_SIZE size) {
  long page = sysconf(_SC_PAGESIZE);
  size_t span = ((size + 8 + (size_t)page - 1) / (size_t)page) * (size_t)page;
  uint8_t *map = mmap(NULL, span + (size_t)page, PROT_READ | PROT_WRITE,
                      MAP_PRIVATE | MAP_ANONYMOUS, -1, 0);
  uint8_t *guard;
  size_t k;
  int refused = 1;
  pcre2_code *out[3] = {NULL, NULL, NULL};

  if (map == MAP_FAILED) {
    printf("FAIL mmap\n");
    failures++;
    return;
  }
  guard = map + span;
  CHECK(mprotect(guard, (size_t)page, PROT_NONE) == 0);

  memcpy(guard - size, stream, size);
  CHECK(cg_pcre2_serialize_decode_n(out, 3, guard - size, size, NULL) == 3);
  for (k = 0; k < 3; k++) {
    pcre2_code_free(out[k]);
    out[k] = NULL;
  }
  memcpy(guard - size - 8, stream, size);
  memset(guard - 8, 'x', 8);
  CHECK(cg_pcre2_serialize_decode_n(out, 3, guard - size - 8, size + 8, NULL) ==
        3);
  for (k = 0; k < 3; k++) {
    pcre2_code_free(out[k]);
    out[k] = NULL;
  }

  for (k = 0; k < size; k++) {
    uint8_t *p = guard - k;
    int rc;
    memcpy(p, stream, k);
    rc = cg_pcre2_serialize_decode_n(out, 3, p, k, NULL);
    if (rc != PCRE2_ERROR_BADSERIALIZEDDATA || out[0] != NULL) {
      printf("  first %zu bytes: %d\n", k, rc);
      refused = 0;
    }
  }
  CHECK(refused);

  memcpy(guard - size, stream, size);
  put_le(guard - size + LENGTH_AT, size + 1, 8);
  CHECK(cg_pcre2_serialize_decode_n(out, 3, guard - size, size, NULL) ==
        PCRE2_ERROR_BADSERIALIZEDDATA);
  put_le(guard - size + LENGTH_AT, UINT64_MAX, 8);
  CHECK(cg_pcre2_serialize_decode_n(out, 3, guard - size, size, NULL) ==
        PCRE2_ERROR_BADSERIALIZEDDATA);
  CHECK(cg_pcre2_serialize_decode_n(out, 3, guard - size, PTRDIFF_MAX + (PCRE2_SIZE)1,
                                 NULL) == PCRE2_ERROR_BADDATA);
  CHECK(cg_pcre2_serialize_decode_n(NULL, 3, stream, size, NULL) ==
        PCRE2_ERROR_NULL);
  CHECK(cg_pcre2_serialize_decode_n(out, 0, stream, size, NULL) ==
        PCRE2_ERROR_BADDATA);
  CHECK(out[0] == NULL);
  munmap(map, span + (size_t)page);
}

typedef pcre2_code *(*compile_fn)(PCRE2_SPTR, PCRE2_SIZE, uint32_t, int *,
                                  PCRE2_SIZE *, pcre2_compile_context *);
typedef int32_t (*encode_fn)(const pcre2_code **, int32_t, uint8_t **,
                             PCRE2_SIZE *, pcre2_general_context *);
typedef void (*free_bytes_fn)(uint8_t *);
typedef void (*code_free_fn)(pcre2_code *);
typedef int (*config_fn)(uint32_t, void *);

/* Negative: a stream from Wolfi's libpcre2-8 10.49 is BADMAGIC. The real
library is loaded by path, with its own symbols bound first. */
static void libpcre2_stream(void) {
  static const char *paths[] = {"/usr/lib/libpcre2-8.so.0",
                                "/usr/lib64/libpcre2-8.so.0"};
  void *h = NULL;
  size_t i;
  compile_fn up_compile;
  encode_fn up_encode;
  free_bytes_fn up_free;
  code_free_fn up_code_free;
  config_fn up_config;
  char version[64] = "";
  pcre2_code *re, *out[1] = {NULL};
  uint8_t *bytes = NULL;
  PCRE2_SIZE size = 0;
  int err;
  PCRE2_SIZE off;

  for (i = 0; h == NULL && i < sizeof(paths) / sizeof(paths[0]); i++)
    h = dlopen(paths[i], RTLD_NOW | RTLD_LOCAL | RTLD_DEEPBIND);
  if (h == NULL) {
    printf("SKIP libpcre2-stream: Wolfi's libpcre2-8.so.0 is not installed\n");
    return;
  }
  up_compile = (compile_fn)dlsym(h, "pcre2_compile_8");
  up_encode = (encode_fn)dlsym(h, "pcre2_serialize_encode_8");
  up_free = (free_bytes_fn)dlsym(h, "pcre2_serialize_free_8");
  up_code_free = (code_free_fn)dlsym(h, "pcre2_code_free_8");
  up_config = (config_fn)dlsym(h, "pcre2_config_8");
  CHECK(up_compile && up_encode && up_free && up_code_free && up_config);
  if (!(up_compile && up_encode && up_free && up_code_free && up_config))
    return;
  up_config(PCRE2_CONFIG_VERSION, version);
  printf("     loaded libpcre2 %s\n", version);
  CHECK(strncmp(version, "10.", 3) == 0 && strstr(version, "(cg)") == NULL);

  re = up_compile((PCRE2_SPTR) "abc", 3, 0, &err, &off, NULL);
  CHECK(re != NULL);
  if (re == NULL) return;
  CHECK(up_encode((const pcre2_code **)&re, 1, &bytes, &size, NULL) == 1);
  if (bytes != NULL) {
    CHECK(size > 16);
    CHECK(pcre2_serialize_get_number_of_codes(bytes) == PCRE2_ERROR_BADMAGIC);
    CHECK(pcre2_serialize_decode(out, 1, bytes, NULL) == PCRE2_ERROR_BADMAGIC);
    CHECK(out[0] == NULL);
    up_free(bytes);
  }
  up_code_free(re);
  dlclose(h);
}

/* Negative: a stored capture count above the pattern's bound. The stream
holds "x" then "a(b+)c"; the facts end the stream, and "a(b+)c" has no
names or first bitmap, so its count is the 13 bytes before the end. */
static void capture_count(void) {
  pcre2_code *codes[2], *out[2];
  pcre2_code *mark = (pcre2_code *)&out;
  uint8_t *bytes = NULL;
  PCRE2_SIZE size = 0;
  uint8_t *at;
  int i, rc;

  for (i = 0; i < 2; i++)
    codes[i] = pcre2_compile((PCRE2_SPTR)(i == 0 ? "x" : "a(b+)c"),
                             PCRE2_ZERO_TERMINATED, 0, &(int){0},
                             &(PCRE2_SIZE){0}, NULL);
  CHECK(codes[0] != NULL && codes[1] != NULL);
  CHECK(pcre2_serialize_encode((const pcre2_code **)codes, 2, &bytes, &size,
                               NULL) == 2);
  for (i = 0; i < 2; i++) pcre2_code_free(codes[i]);
  if (bytes == NULL || size < HEADER_LEN + 13) return;
  at = bytes + size - 13;
  CHECK(at[0] == 1 && at[1] == 0 && at[2] == 0 && at[3] == 0);
  /* 4 groups cannot fit in 6 bytes. */
  put_le(at, 4, 4);
  for (i = 1; i <= 2; i++) {
    out[0] = out[1] = mark;
    CHECK(pcre2_serialize_decode(out, i, bytes, NULL) ==
          PCRE2_ERROR_BADSERIALIZEDDATA);
    CHECK(out[0] == mark && out[1] == mark);
  }
  /* 3 is the bound: it decodes, and its first use refuses it. */
  put_le(at, 3, 4);
  rc = pcre2_serialize_decode(out, 2, bytes, NULL);
  CHECK(rc == 2);
  if (rc == 2) {
    PCRE2_SIZE ov[6];
    run(out[1], "abbc", &rc, ov);
    CHECK(rc == PCRE2_ERROR_BADSERIALIZEDDATA);
    for (i = 0; i < 2; i++) pcre2_code_free(out[i]);
  }
  pcre2_serialize_free(bytes);
}

int main(void) {
  uint8_t *stream = NULL;
  PCRE2_SIZE size = 0;
  round_trip(&stream, &size);
  if (stream != NULL) {
    argument_checks(stream);
    truncation(stream, size);
    bounded(stream, size);
    pcre2_serialize_free(stream);
  }
  libpcre2_stream();
  capture_count();
  return report();
}
