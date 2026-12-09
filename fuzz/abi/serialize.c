/* serialize.c: the serialized-stream fuzz target (fuzz/abi/README.md,
"The serialize target", #1545). libselinux hands every regex stored in
file_contexts.bin to pcre2_serialize_decode, so the stream is input a
consumer reads from a file. Built and run by ci/fuzz-abi.sh as the
fuzzsupport harness is: clang-21 -fsanitize=fuzzer,address,undefined,
linked with -lpcre2-W against cg-pcre2's library, with cg-pcre2-abi.h's
wrappers and checks, once for each code-unit width W
(-DPCRE2_CODE_UNIT_WIDTH=8, 16 or 32, #2221). The stream is bytes at
every width; its header names the width, and each library decodes its
own (cg_pcre2_serialize_decode_n_W).

Input: 4 bytes of settings, then the stream.
  byte 0  bits 0-2: the number of codes asked for (0 to 7); bit 3: ask
          for -1 instead
  byte 1, 2  match options, one bit each (p3s_match_bits), little-endian
  byte 3  bit 0: pcre2_jit_compile each code; bit 1: pcre2_dfa_match too;
          bit 2: decode with a NULL general context; bit 3: match data of
          a fixed size, not from the pattern
For each input:
  - the stream is copied to end at the unreadable page (p3_init), so a
    read past it faults even from the uninstrumented library; a stream
    that declares fewer bytes than it has is decoded again from a copy
    that ends at the page at its declared length, and must decode the
    same;
  - pcre2_serialize_get_number_of_codes and pcre2_serialize_decode run
    when the bytes meet their contract (8 readable bytes, and the whole
    header and declared length when the magic is cg-pcre2's);
    cg_pcre2_serialize_decode_n_W always runs. The two decodes must return
    the same, a success must decode min(asked, number of codes), and no
    slot past the count asked for may be written;
  - each decoded code gets every pcre2_pattern_info item (its size, then
    its value, and the bitmap and name table read through), a match (and
    the checks after it, cg-pcre2-abi.h) on a subject of the stream's
    last whole code units after its header, at most P3S_MAX_SUBJECT,
    and pcre2_code_free;
  - the codes cg_pcre2_serialize_decode_n made are encoded again; the new
    stream must decode to as many codes, and is freed with
    pcre2_serialize_free.
With CG_PCRE2_SERIALIZE_SEEDS set it writes its seeds instead
(serialize-seeds.c) and exits. */

#include <stdarg.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

#ifndef PCRE2_CODE_UNIT_WIDTH
#define PCRE2_CODE_UNIT_WIDTH 8
#endif
#pragma clang diagnostic ignored "-Wunused-function"
#include "cg-pcre2-abi.h"
#include "serialize-seeds.c"

#define P3S_SLOTS 8
#define P3S_SETTINGS 4
#define P3S_MAX_SUBJECT 1000
#define P3S_HEADER 28

static const uint8_t p3s_magic[8] = "pcre3sz";

static const uint32_t p3s_match_bits[] = {
  PCRE2_ANCHORED, PCRE2_ENDANCHORED, PCRE2_NOTBOL, PCRE2_NOTEOL,
  PCRE2_NOTEMPTY, PCRE2_NOTEMPTY_ATSTART, PCRE2_PARTIAL_HARD,
  PCRE2_PARTIAL_SOFT, PCRE2_NO_JIT, PCRE2_COPY_MATCHED_SUBJECT,
  PCRE2_DISABLE_RECURSELOOP_CHECK, PCRE2_DFA_SHORTEST,
};

static int p3s_sentinel;
#define P3S_UNSET ((pcre2_code *)(void *)&p3s_sentinel)

/* True when pcre2_serialize_decode may read these `n` bytes: at least 8;
for cg-pcre2's magic, the header and the length it declares. */
static int p3s_contract(const uint8_t *s, size_t n)
{
uint64_t declared = 0;
if (n < 8) return 0;
if (memcmp(s, p3s_magic, 8) != 0) return 1;
if (n < P3S_HEADER) return 0;
for (int i = 7; i >= 0; i--) declared = declared << 8 | s[20 + i];
return declared <= n;
}

static void p3s_info(const pcre2_code *code)
{
for (uint32_t what = 0; what <= PCRE2_INFO_EXTRAOPTIONS; what++)
  {
  union { uint64_t u64; const uint8_t *p; uint8_t b[64]; } v;
  int size = pcre2_pattern_info(code, what, NULL);
  if (size < 0) continue;
  if ((size_t)size > sizeof(v))
    p3_finding("pcre2_pattern_info(%u) needs %d bytes", what, size);
  memset(&v, 0, sizeof(v));
  if (pcre2_pattern_info(code, what, &v) != 0) continue;
  if (what == PCRE2_INFO_FIRSTBITMAP && v.p != NULL)
    {
    /* 32 bytes at every width. */
    unsigned sum = 0;
    for (int i = 0; i < 32; i++) sum += v.p[i];
    p3_sink += sum;
    }
  }
  {
  /* The name table's entries are NAMEENTRYSIZE code units each. */
  uint32_t count = 0, entry = 0;
  PCRE2_SPTR table = NULL;
  if (pcre2_pattern_info(code, PCRE2_INFO_NAMECOUNT, &count) == 0 &&
      pcre2_pattern_info(code, PCRE2_INFO_NAMEENTRYSIZE, &entry) == 0 &&
      pcre2_pattern_info(code, PCRE2_INFO_NAMETABLE, &table) == 0 &&
      count > 0)
    {
    if (table == NULL) p3_finding("%u names but no name table", count);
    p3_touch(table, 0, (size_t)count * entry);
    }
  }
}

static void p3s_use(pcre2_code *code, PCRE2_SPTR subject, size_t len,
  uint32_t mopts, uint8_t flags, pcre2_match_context *mctx)
{
pcre2_match_data *md;
p3s_info(code);
if (flags & 1)
  (void)pcre2_jit_compile(code, PCRE2_JIT_COMPLETE|PCRE2_JIT_PARTIAL_SOFT|
    PCRE2_JIT_PARTIAL_HARD);
md = (flags & 8) ? P3_RAW(pcre2_match_data_create)(4, p3_gctx) :
  pcre2_match_data_create_from_pattern(code, p3_gctx);
if (md == NULL)
  {
  /* A pending code whose compile fails has no match data. */
  return;
  }
(void)pcre2_match(code, subject, len, 0, mopts & ~PCRE2_DFA_SHORTEST, md,
  mctx);
if (flags & 2)
  {
  int ws[100];
  (void)pcre2_dfa_match(code, subject, len, 0, mopts &
    ~(PCRE2_NO_JIT|PCRE2_COPY_MATCHED_SUBJECT|
      PCRE2_DISABLE_RECURSELOOP_CHECK), md, mctx, ws, 100);
  }
pcre2_match_data_free(md);
}

/* The codes cg_pcre2_serialize_decode_n made, encoded again: the stream
must decode to as many. */
static void p3s_roundtrip(pcre2_code **codes, int n)
{
uint8_t *bytes = NULL;
PCRE2_SIZE size = 0;
pcre2_code *again[P3S_SLOTS];
int rc = p3_rc("pcre2_serialize_encode", pcre2_serialize_encode(
  (const pcre2_code **)codes, n, &bytes, &size, p3_gctx));
if (rc < 0) return;
if (rc != n) p3_finding("pcre2_serialize_encode of %d codes returned %d", n, rc);
if (bytes == NULL || size < P3S_HEADER || size > P3_STREAM_SPAN)
  p3_finding("pcre2_serialize_encode gave %zu bytes at %p", (size_t)size,
    (void *)bytes);
if (pcre2_serialize_get_number_of_codes(bytes) != n)
  p3_finding("a stream of %d codes reports %d", n,
    pcre2_serialize_get_number_of_codes(bytes));
memcpy(p3_stream_end - size, bytes, size);
rc = p3_rc("cg_pcre2_serialize_decode_n",
  p3_decode_n_w(again, n, p3_stream_end - size, size, p3_gctx));
/* A forged pattern can compile and then fail on its second compile
only through limits; anything else must decode again. */
if (rc != n && rc != PCRE2_ERROR_NOMEMORY)
  p3_finding("a re-encoded stream of %d codes decoded to %d", n, rc);
for (int i = 0; i < rc; i++) pcre2_code_free(again[i]);
pcre2_serialize_free(bytes);
}

int LLVMFuzzerInitialize(int *argc, char ***argv);
int LLVMFuzzerTestOneInput(const uint8_t *data, size_t size);

int LLVMFuzzerInitialize(int *argc, char ***argv)
{
const char *seeds = getenv("CG_PCRE2_SERIALIZE_SEEDS");
(void)argc;
(void)argv;
p3_init();
if (seeds != NULL)
  {
  const char *from = getenv("CG_PCRE2_SERIALIZE_FROM");
  const char *patterns = getenv("CG_PCRE2_SERIALIZE_PATTERNS");
  if (from == NULL || patterns == NULL)
    {
    fprintf(stderr, "serialize: CG_PCRE2_SERIALIZE_SEEDS needs "
      "CG_PCRE2_SERIALIZE_FROM and CG_PCRE2_SERIALIZE_PATTERNS\n");
    exit(2);
    }
  write_seeds(from, patterns, seeds);
  exit(0);
  }
return 0;
}

int LLVMFuzzerTestOneInput(const uint8_t *data, size_t size)
{
pcre2_code *a[P3S_SLOTS], *b[P3S_SLOTS];
pcre2_general_context *g;
pcre2_match_context *mctx;
uint8_t *stream;
PCRE2_UCHAR *subject;
size_t n, slen;
int32_t want;
uint32_t mopts = 0, bits;
uint8_t flags;
int ra = 0, rb, count = 0, plain;

if (P3_SELFTEST("crash")) p3_finding("selftest: a planted serialize crash");
if (size < P3S_SETTINGS || size - P3S_SETTINGS > P3_STREAM_SPAN) return 0;
want = (data[0] & 8) ? -1 : (int32_t)(data[0] & 7);
bits = (uint32_t)data[1] | (uint32_t)data[2] << 8;
for (size_t i = 0; i < sizeof(p3s_match_bits) / sizeof(p3s_match_bits[0]); i++)
  if (bits & (1u << i)) mopts |= p3s_match_bits[i];
flags = data[3];
g = (flags & 4) ? NULL : p3_gctx;
n = size - P3S_SETTINGS;
stream = p3_stream_end - n;
memcpy(stream, data + P3S_SETTINGS, n);

/* The subject: the stream's last whole code units after the header (at
most P3S_MAX_SUBJECT), in their own block, since the stream's span is
reused below. */
slen = n > P3S_HEADER ? (n - P3S_HEADER) / P3_UNIT : 0;
if (slen > P3S_MAX_SUBJECT) slen = P3S_MAX_SUBJECT;
subject = malloc((slen + 1) * P3_UNIT);
if (subject == NULL) abort();
memcpy(subject, stream + (n - slen * P3_UNIT), slen * P3_UNIT);

for (int i = 0; i < P3S_SLOTS; i++) a[i] = b[i] = P3S_UNSET;
plain = p3s_contract(stream, n);
if (n >= 8 && (memcmp(stream, p3s_magic, 8) != 0 || n >= P3S_HEADER))
  count = p3_rc("pcre2_serialize_get_number_of_codes",
    pcre2_serialize_get_number_of_codes(stream));
if (plain)
  ra = p3_rc("pcre2_serialize_decode",
    pcre2_serialize_decode(a, want, stream, g));
rb = p3_rc("cg_pcre2_serialize_decode_n",
  p3_decode_n_w(b, want, stream, n, g));

if (plain && ra != rb)
  p3_finding("pcre2_serialize_decode returned %d, cg_pcre2_serialize_decode_n "
    "%d", ra, rb);
if (rb > 0)
  {
  int expect = count < want ? count : want;
  if (count <= 0 || rb != expect)
    p3_finding("decoded %d codes of %d, asking for %d", rb, count, want);
  }
for (int i = 0; i < P3S_SLOTS; i++)
  {
  int asked = want > 0 ? want : 0;
  if (i >= asked && (a[i] != P3S_UNSET || b[i] != P3S_UNSET))
    p3_finding("a decode wrote slot %d of the %d asked for", i, asked);
  if (i < rb && (b[i] == NULL || b[i] == P3S_UNSET))
    p3_finding("cg_pcre2_serialize_decode_n returned %d but slot %d is %p",
      rb, i, (void *)b[i]);
  if (plain && i < ra && (a[i] == NULL || a[i] == P3S_UNSET))
    p3_finding("pcre2_serialize_decode returned %d but slot %d is %p", ra, i,
      (void *)a[i]);
  }
/* A stream that declares fewer bytes than it has: decoded again from a
copy that ends at the unreadable page at its declared length, so a read
past that length faults. */
if (plain && n >= P3S_HEADER && memcmp(stream, p3s_magic, 8) == 0)
  {
  uint64_t declared = 0;
  for (int i = 7; i >= 0; i--) declared = declared << 8 | stream[20 + i];
  if (declared >= P3S_HEADER && declared < n)
    {
    pcre2_code *c[P3S_SLOTS];
    int rc;
    memmove(p3_stream_end - declared, stream, (size_t)declared);
    rc = p3_rc("pcre2_serialize_decode", pcre2_serialize_decode(c, want,
      p3_stream_end - declared, g));
    if (rc != ra)
      p3_finding("pcre2_serialize_decode returned %d on the stream's %llu "
        "declared bytes, %d with %zu after them", rc,
        (unsigned long long)declared, ra, n - (size_t)declared);
    for (int i = 0; i < rc; i++) pcre2_code_free(c[i]);
    }
  }
/* The codes own their bytes: the caller may reuse the buffer. */
memset(stream, 0xA5, n);

mctx = P3_RAW(pcre2_match_context_create)(p3_gctx);
if (mctx == NULL) abort();
(void)pcre2_set_match_limit(mctx, 1000);
(void)pcre2_set_depth_limit(mctx, 100);
(void)pcre2_set_heap_limit(mctx, 1000);
for (int i = 0; i < rb; i++) p3s_use(b[i], subject, slen, mopts, flags, mctx);
for (int i = 0; i < ra; i++) p3s_use(a[i], subject, slen, mopts, flags, mctx);
if (rb > 0) p3s_roundtrip(b, rb);
for (int i = 0; i < rb; i++) pcre2_code_free(b[i]);
for (int i = 0; i < ra; i++) pcre2_code_free(a[i]);
pcre2_serialize_free(NULL);
pcre2_match_context_free(mctx);
free(subject);
p3_end_input();
return 0;
}
