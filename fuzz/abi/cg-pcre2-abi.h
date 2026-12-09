/* cg-pcre2-abi.h: what the patched pcre2_fuzzsupport.c includes in place of
libpcre2's pcre2_internal.h (fuzz/abi/README.md, design 8 "ABI fuzz harness
(as built)").

The harness is built with -fsanitize=fuzzer,address,undefined and linked
with -lpcre2-W against cg-pcre2's libpcre2-W.so.0, once for each code-unit
width W (8, 16 and 32: -DPCRE2_CODE_UNIT_WIDTH=W, #2221). Everything here
uses pcre2.h's unsuffixed names, PCRE2_UCHAR and PCRE2_SPTR, and counts
buffer sizes in code units, so one source serves every width; the guard
after a buffer stays P3_GUARD bytes. cg-pcre2's own code is Rust
without ASan instrumentation, so ASan sees the C side (the harness, these
checks, every malloc/free/memcpy through libc) and this file adds what it
cannot see:

  - Every pcre2_* call the harness makes goes through a wrapper below that
    aborts on PCRE2_ERROR_INTERNAL: the code a panic caught by cg-pcre2's
    guard() becomes (design 5.3 rule 1). A NULL from a *_create call is
    already an abort in the harness.
  - Contexts and match data come from one general context whose malloc and
    free track their blocks (design 5.3 rule 8). A free of a block this
    allocator did not hand out, or with the wrong memory_data, is a
    finding; ASan reports a double free; p3_end_input() requires every
    block of the input to be freed.
  - pcre2_dfa_match gets a heap workspace with guard words after it.
  - After pcre2_match, the ovector is checked against the subject, the
    substring functions copy into caller buffers with guard bytes after
    them (and into a buffer one unit short, which must stay untouched),
    pcre2_substring_get/list_get blocks are freed, the mark is read
    through its length unit, and pcre2_substitute reuses the match data
    (PCRE2_SUBSTITUTE_MATCHED) with an exact output buffer.
  - The callout the harness installs is wrapped: each callout block's
    pointers and offsets are read and checked before the harness's
    callout runs.
  - Each compiled code is copied with pcre2_code_copy and
    pcre2_code_copy_with_tables, and each copy must answer a probe match
    as the original does. Three inputs in four (by a hash of the
    pattern) then hand the harness a copy and free the original, compile
    on a copy of the compile context and match on copies of the match
    context, so the harness's checks run on a code that outlives its
    original (#1567); the code compiled on the context copy must answer
    as one compiled on the context itself. Freed blocks are overwritten (the tracking free
    and ASan's free fill), so a copy that still reads its original's
    memory answers differently.
  - pcre2_callout_enumerate runs on each compiled code, to the end and
    stopped at one block, with every block checked against the pattern;
    pcre2_pattern_convert runs on each pattern, into an allocated buffer
    and caller buffers with guard bytes, and its output is compiled
    (#1570).
  - Each compiled code is serialized and decoded again with
    cg_pcre2_serialize_decode_n_W from buffers that end at an unreadable page:
    the stream, a prefix of it, and a forged copy (the input's bytes
    XORed over it, its declared length changed), so a decoder read past
    the caller's length faults.
  - p3_init(), from LLVMFuzzerInitialize, refuses to run unless
    PCRE2_CONFIG_VERSION contains "(cg)": a binary that resolved Wolfi's
    libpcre2-W instead must not fuzz. CG_PCRE2_ABI_PREFLIGHT=1 prints the
    version and the library's path and exits.

-DCG_PCRE2_ABI_SELFTEST builds a test-only shim on top, selected by the
CG_PCRE2_ABI_SELFTEST environment variable (ci/fuzz-abi.sh --selftest). Each
mode plants one fault that a check must report:
  - "overrun": a one-byte write, in C, past a caller buffer of exactly the
    substring's size (in bytes, at every width), which ASan must report;
  - "guard": pcre2_substring_copy_bynumber is told the buffer is one unit
    longer than it is, so the library's own terminator lands in the guard
    bytes;
  - "internal": pcre2_match's result becomes PCRE2_ERROR_INTERNAL;
  - "leak": a pcre2_substring_get_bynumber block is not freed, which
    p3_end_input() must report;
  - "foreign": a block from malloc, not from the tracking allocator, is
    freed through it;
  - "memdata": the tracking free is called with the wrong memory_data;
  - "workspace": a write, in C, into the first guard word after the DFA
    workspace;
  - "callout": the checks see a callout block whose current_position is
    one past the subject;
  - "lsan": a malloc the input never frees, which LeakSanitizer must
    report (libFuzzer then saves a leak-* artifact);
  - "copy": the answer of a code copy whose original was freed is
    changed, which the copy check must report (copy mode 1 forced);
  - "mark-tail": the copy's probe reads the unit of the mark just past
    the P3_PROBE_MARK it keeps as another one, so the copy check must
    compare the whole mark (a pattern whose mark is longer, at 16 and 32
    bits);
  - "substring-copy-tail", "substring-get-tail": the last unit of the
    pcre2_substring_copy_bynumber or _get_bynumber copy is changed, so
    each copy check must compare every unit (a substring of two or more);
  - "copy-limit": that copy's probe instead hits the match limit with
    another ovector, which the check must let pass ("copy-limit-info":
    and reports one more capture group, which it must report);
  - "jitstack": the input's match context takes a JIT stack through a
    callback (#1566), whose calls are logged (none: the harness's JIT
    match keeps PCRE2_DISABLE_RECURSELOOP_CHECK, which upstream's JIT
    does not take, so neither library calls it);
  - "jitstack-leak": a JIT stack the input made is not freed, which
    p3_end_input() must report.
Without the variable the selftest build behaves as the normal one and logs
each exercise it reaches. */

#ifndef CG_PCRE2_ABI_H
#define CG_PCRE2_ABI_H

#if PCRE2_CODE_UNIT_WIDTH != 8 && PCRE2_CODE_UNIT_WIDTH != 16 && \
    PCRE2_CODE_UNIT_WIDTH != 32
#error "cg-pcre2-abi.h needs PCRE2_CODE_UNIT_WIDTH 8, 16 or 32"
#endif

#include <dlfcn.h>
#include <stdint.h>
#include <sys/mman.h>
#include <unistd.h>
#include <pcre2.h>

/* Bytes per code unit. */
#define P3_UNIT sizeof(PCRE2_UCHAR)
#define P3_STR_(x) #x
#define P3_STR(x) P3_STR_(x)
/* The width's own function for a name the wrappers below redefine
(pcre2_compile_8 for pcre2_compile at 8 bits): the ## keeps the name from
expanding to its wrapper. */
#define P3_CAT_(a, b) a##b
#define P3_CAT(a, b) P3_CAT_(a, b)
#define P3_RAW(f) P3_CAT(f##_, PCRE2_CODE_UNIT_WIDTH)

/* Exercise pcre2_jit_compile and the JIT dispatch of pcre2_match, as
OSS-Fuzz's JIT build does. cg-pcre2 runs its normal matcher for both
(design 4.7). SUPPORT_DIFF_FUZZ stays off: it compares pcre2_match with
itself here. */
#define SUPPORT_JIT 1

#define P3_GUARD 16      /* guard bytes after a caller buffer */
#define P3_GUARD_BYTE 0xA5
#define P3_GUARD_WORDS 16 /* guard ints after the DFA workspace */
#define P3_GUARD_WORD 0x5A5A5A5A
#define P3_HDR_MAGIC 0x70637265334142ULL /* "pcre3AB" */

/* ------------------------------------------------------------ findings */

static void p3_finding(const char *fmt, ...)
  __attribute__((noreturn, format(printf, 1, 2)));

static void p3_finding(const char *fmt, ...)
{
va_list ap;
fprintf(stderr, "cg-pcre2-abi: FINDING: ");
va_start(ap, fmt);
vfprintf(stderr, fmt, ap);
va_end(ap);
fprintf(stderr, "\n");
abort();
}

#ifdef CG_PCRE2_ABI_SELFTEST
static const char *p3_selftest(void)
{
const char *s = getenv("CG_PCRE2_ABI_SELFTEST");
return s == NULL ? "" : s;
}
#define P3_SELFTEST(name) (strcmp(p3_selftest(), (name)) == 0)
#define P3_LOG(...) fprintf(stderr, "cg-pcre2-abi: selftest: " __VA_ARGS__)
#else
#define P3_SELFTEST(name) 0
#define P3_LOG(...) ((void)0)
#endif

static int p3_rc(const char *fn, int rc)
{
if (rc == PCRE2_ERROR_INTERNAL)
  p3_finding("%s returned PCRE2_ERROR_INTERNAL (a panic caught by guard())",
    fn);
return rc;
}

/* ----------------------------------------------- tracking allocator */

typedef struct { uint64_t magic; uint64_t size; } p3_hdr;
_Static_assert(sizeof(p3_hdr) == 16, "keeps blocks 16-byte aligned");

static char p3_memory_data;          /* its address is the memory_data */
static long p3_live;                 /* blocks handed out, not yet freed */
static long p3_baseline;             /* p3_live once the context exists */
static pcre2_general_context *p3_gctx;

static void *p3_malloc(size_t size, void *data)
{
p3_hdr *h;
if (data != &p3_memory_data)
  p3_finding("general context malloc called with memory_data %p, not %p",
    data, (void *)&p3_memory_data);
if (size > SIZE_MAX - sizeof(p3_hdr)) return NULL;
h = malloc(sizeof(p3_hdr) + size);
if (h == NULL) return NULL;
h->magic = P3_HDR_MAGIC;
h->size = size;
p3_live++;
return h + 1;
}

static void p3_free(void *block, void *data)
{
p3_hdr *h;
if (data != &p3_memory_data)
  p3_finding("general context free called with memory_data %p, not %p",
    data, (void *)&p3_memory_data);
if (block == NULL) return;
h = (p3_hdr *)block - 1;
/* A double free reads a freed header here: ASan reports it first. */
if (h->magic != P3_HDR_MAGIC)
  p3_finding("general context free of %p, a block it did not allocate",
    block);
h->magic = 0;
p3_live--;
/* A block still read after its free then reads this, not its old bytes. */
memset(h + 1, 0xDB, h->size);
free(h);
}

/* ASan fills a freed libc block (cg-pcre2's own heap) too, so a code copy
that reads its freed original's memory meets the fill. */
const char *__asan_default_options(void);
const char *__asan_default_options(void)
{
return "max_free_fill_size=65536:free_fill_byte=219";
}

/* --------------------------------------------- per-call state, checks */

static PCRE2_SIZE p3_pattern_length;  /* of the last compile */
static PCRE2_SPTR p3_subject;         /* of the running match */
static PCRE2_SIZE p3_subject_length;
static int (*p3_user_callout)(pcre2_callout_block *, void *);
static void *p3_user_callout_data;
static volatile unsigned p3_sink;     /* keeps the reads below */

/* Reads [from, to) of the subject in instrumented code. */
static void p3_touch(PCRE2_SPTR s, PCRE2_SIZE from, PCRE2_SIZE to)
{
unsigned sum = 0;
for (PCRE2_SIZE i = from; i < to; i++) sum += s[i];
p3_sink += sum;
}

/* Each set pair inside the subject; the pairs a result covers. */
static void p3_check_ovector(const char *fn, int rc, pcre2_match_data *md,
  PCRE2_SPTR subject, PCRE2_SIZE length)
{
uint32_t count = pcre2_get_ovector_count(md);
PCRE2_SIZE *ov = pcre2_get_ovector_pointer(md);
uint32_t pairs;
if (rc == PCRE2_ERROR_PARTIAL) pairs = 1;
else if (rc == 0) pairs = count;
else if (rc > 0) pairs = (uint32_t)rc;
else return;
if (pairs > count)
  p3_finding("%s returned %d with an ovector of %u pairs", fn, rc, count);
if (ov == NULL) p3_finding("pcre2_get_ovector_pointer returned NULL");
for (uint32_t i = 0; i < pairs; i++)
  {
  PCRE2_SIZE s = ov[2*i], e = ov[2*i+1];
  if (s == PCRE2_UNSET && e == PCRE2_UNSET && i > 0) continue;
  if (s > length || e > length)
    p3_finding("%s: ovector pair %u is (%zu, %zu), subject length %zu",
      fn, i, (size_t)s, (size_t)e, (size_t)length);
  p3_touch(subject, s < e ? s : e, s < e ? e : s);
  }
}

/* A mark is NUL-terminated, with its length in the unit before it
(pcre2api, pcre2_get_mark). */
static void p3_check_mark(const char *what, PCRE2_SPTR mark)
{
if (mark == NULL) return;
PCRE2_SIZE len = mark[-1];
p3_touch(mark, 0, len);
if (mark[len] != 0)
  p3_finding("%s: mark of length %zu is not NUL-terminated", what,
    (size_t)len);
}

/* A caller buffer of `units` units followed by P3_GUARD guard bytes (none
under the "overrun" selftest), every byte filled with the guard byte. */
static PCRE2_UCHAR *p3_guarded(PCRE2_SIZE units)
{
size_t guard = P3_SELFTEST("overrun") ? 0 : P3_GUARD;
if (units > (SIZE_MAX - guard) / P3_UNIT) abort();
PCRE2_UCHAR *buf = malloc(units * P3_UNIT + guard);
if (buf == NULL) abort();
memset(buf, P3_GUARD_BYTE, units * P3_UNIT + guard);
return buf;
}

static void p3_check_guard(const char *fn, const PCRE2_UCHAR *buf,
  PCRE2_SIZE units)
{
const uint8_t *g = (const uint8_t *)(buf + units);
for (size_t i = 0; i < P3_GUARD; i++)
  if (g[i] != P3_GUARD_BYTE)
    p3_finding("%s wrote past the caller's %zu-unit buffer (guard byte %zu)",
      fn, (size_t)units, i);
}

static void p3_check_untouched(const char *fn, const PCRE2_UCHAR *buf,
  PCRE2_SIZE units)
{
const uint8_t *b = (const uint8_t *)buf;
for (size_t i = 0; i < units * P3_UNIT + P3_GUARD; i++)
  if (b[i] != P3_GUARD_BYTE)
    p3_finding("%s wrote into a short buffer it refused (byte %zu)", fn, i);
}

/* The substring functions on group n of a match. */
static void p3_substring(pcre2_match_data *md, uint32_t n, PCRE2_SPTR subject)
{
PCRE2_SIZE len, bl, s, e, room;
PCRE2_UCHAR *buf, *got;
PCRE2_SIZE *ov = pcre2_get_ovector_pointer(md);
int rc;

rc = p3_rc("pcre2_substring_length_bynumber",
  pcre2_substring_length_bynumber(md, n, &len));
if (rc != 0) return;
s = ov[2*n];
e = ov[2*n+1];
if (len != (s < e ? e - s : 0))
  p3_finding("pcre2_substring_length_bynumber(%u) = %zu for (%zu, %zu)", n,
    (size_t)len, (size_t)s, (size_t)e);
if (len == SIZE_MAX) abort();

/* Room for the substring and its terminator. Under the "guard" selftest
the space before the guard is one unit less than the library is told, so
its terminator lands in the guard. */
room = len + 1;
if (P3_SELFTEST("guard"))
  {
  P3_LOG("telling the library a %zu-unit buffer has %zu units\n",
    (size_t)len, (size_t)(len + 1));
  room = len;
  }
buf = p3_guarded(room);
bl = len + 1;
rc = p3_rc("pcre2_substring_copy_bynumber",
  pcre2_substring_copy_bynumber(md, n, buf, &bl));
if (P3_SELFTEST("overrun"))
  {
  /* buf has exactly len + 1 units and no guard here. */
  P3_LOG("writing one byte past a %zu-byte caller buffer\n",
    (size_t)((len + 1) * P3_UNIT));
  ((volatile uint8_t *)buf)[(len + 1) * P3_UNIT] = 0;
  }
p3_check_guard("pcre2_substring_copy_bynumber", buf, room);
if (P3_SELFTEST("substring-copy-tail") && len >= 2)
  {
  P3_LOG("changing unit %zu of a %zu-unit copy\n", (size_t)(len - 1),
    (size_t)len);
  buf[len - 1] ^= 1;
  }
if (rc != 0)
  p3_finding("pcre2_substring_copy_bynumber(%u) = %d with room for %zu "
    "units after length %zu", n, rc, (size_t)(len + 1), (size_t)len);
if (bl != len || buf[len] != 0 ||
    memcmp(buf, subject + s, len * P3_UNIT) != 0)
  p3_finding("pcre2_substring_copy_bynumber(%u): wrong copy (length %zu, "
    "expected %zu)", n, (size_t)bl, (size_t)len);
P3_LOG("copied substring %u (%zu units)\n", n, (size_t)len);
free(buf);

/* One unit short: PCRE2_ERROR_NOMEMORY and nothing written. */
buf = p3_guarded(len);
bl = len;
rc = p3_rc("pcre2_substring_copy_bynumber",
  pcre2_substring_copy_bynumber(md, n, buf, &bl));
if (rc != PCRE2_ERROR_NOMEMORY)
  p3_finding("pcre2_substring_copy_bynumber(%u) = %d into a buffer one unit "
    "short", n, rc);
p3_check_untouched("pcre2_substring_copy_bynumber", buf, len);
free(buf);

/* A block from the match data's allocator, freed again. */
rc = p3_rc("pcre2_substring_get_bynumber",
  pcre2_substring_get_bynumber(md, n, &got, &bl));
if (rc == 0)
  {
  if (P3_SELFTEST("substring-get-tail") && len >= 2)
    {
    P3_LOG("changing unit %zu of a %zu-unit block\n", (size_t)(len - 1),
      (size_t)len);
    got[len - 1] ^= 1;
    }
  if (bl != len || got[len] != 0 ||
      memcmp(got, subject + s, len * P3_UNIT) != 0)
    p3_finding("pcre2_substring_get_bynumber(%u): wrong copy", n);
  if (P3_SELFTEST("leak"))
    P3_LOG("not freeing pcre2_substring_get_bynumber's block\n");
  else
    pcre2_substring_free(got);
  }
}

/* After pcre2_match: the ovector, substrings, mark, startchar and a
substitution that reuses the match data. */
static void p3_after_match(const pcre2_code *code, PCRE2_SPTR subject,
  PCRE2_SIZE length, uint32_t options, int rc, pcre2_match_data *md,
  pcre2_match_context *mcontext)
{
uint32_t pairs;
p3_check_ovector("pcre2_match", rc, md, subject, length);
if (rc == PCRE2_ERROR_NOMATCH || rc == PCRE2_ERROR_PARTIAL || rc >= 0)
  p3_check_mark("pcre2_get_mark", pcre2_get_mark(md));
if (rc < 0) return;
if (pcre2_get_startchar(md) > length)
  p3_finding("pcre2_get_startchar is past the subject");
pairs = rc == 0 ? pcre2_get_ovector_count(md) : (uint32_t)rc;
for (uint32_t n = 0; n < pairs; n++) p3_substring(md, n, subject);

/* The list: pcre2_substring_list_get's lengths agree with the ovector. */
  {
  PCRE2_UCHAR **list;
  PCRE2_SIZE *lengths;
  int lrc = p3_rc("pcre2_substring_list_get",
    pcre2_substring_list_get(md, &list, &lengths));
  if (lrc == 0)
    {
    for (uint32_t n = 0; n < pairs; n++)
      {
      PCRE2_SIZE len;
      if (list[n] == NULL) p3_finding("substring list entry %u is NULL", n);
      if (pcre2_substring_length_bynumber(md, n, &len) == 0 &&
          (lengths[n] != len || list[n][len] != 0))
        p3_finding("substring list entry %u disagrees with its length", n);
      }
    if (list[pairs] != NULL)
      p3_finding("substring list is not NULL-terminated after %u entries",
        pairs);
    pcre2_substring_list_free(list);
    }
  }

if (rc == 0) return;

/* Substitute on the same match data, with the match's options as
PCRE2_SUBSTITUTE_MATCHED requires: first with no room
(PCRE2_SUBSTITUTE_OVERFLOW_LENGTH gives the size), then exactly that. */
  {
  static const PCRE2_UCHAR repl[] = {'[', '$', '0', ']', 0};
  const PCRE2_SIZE rlen = sizeof(repl) / sizeof(repl[0]) - 1;
  uint32_t opts = options|PCRE2_SUBSTITUTE_MATCHED|
    PCRE2_SUBSTITUTE_OVERFLOW_LENGTH;
  PCRE2_SIZE need = 0;
  PCRE2_UCHAR *out = p3_guarded(0);
  int src = p3_rc("pcre2_substitute", pcre2_substitute(code, subject,
    length, 0, opts, md, mcontext, repl, rlen, out, &need));
  p3_check_untouched("pcre2_substitute", out, 0);
  free(out);
  P3_LOG("substitute with no room: %d, %zu units needed\n", src, (size_t)need);
  if (src != PCRE2_ERROR_NOMEMORY) return;
  PCRE2_SIZE units = need;
  out = p3_guarded(units);
  src = p3_rc("pcre2_substitute", pcre2_substitute(code, subject, length,
    0, opts, md, mcontext, repl, rlen, out, &need));
  p3_check_guard("pcre2_substitute", out, units);
  if (src >= 0 && (need >= units || out[need] != 0))
    p3_finding("pcre2_substitute: output of %zu units, unterminated or "
      "longer than the %zu it asked for", (size_t)need, (size_t)units);
  P3_LOG("substituted (%d)\n", src);
  free(out);
  }
}

/* --------------------------------------------------------- callouts */

static int p3_callout(pcre2_callout_block *cb, void *data)
{
#ifdef CG_PCRE2_ABI_SELFTEST
pcre2_callout_block planted;
if (P3_SELFTEST("callout"))
  {
  P3_LOG("checking a callout block with current_position past the "
    "subject\n");
  planted = *cb;
  planted.current_position = planted.subject_length + 1;
  cb = &planted;
  }
#endif
(void)data;
if (cb->version > 2) p3_finding("callout block version %u", cb->version);
if (cb->subject != p3_subject || cb->subject_length != p3_subject_length)
  p3_finding("callout block subject (%p, %zu), match subject (%p, %zu)",
    (void *)cb->subject, (size_t)cb->subject_length, (void *)p3_subject,
    (size_t)p3_subject_length);
if (cb->start_match > cb->subject_length ||
    cb->current_position > cb->subject_length)
  p3_finding("callout start_match %zu, current_position %zu, subject %zu",
    (size_t)cb->start_match, (size_t)cb->current_position,
    (size_t)cb->subject_length);
p3_touch(cb->subject, 0, cb->subject_length);
if (cb->offset_vector != NULL)
  for (uint32_t i = 1; i < cb->capture_top; i++)
    {
    PCRE2_SIZE s = cb->offset_vector[2*i], e = cb->offset_vector[2*i+1];
    if ((s != PCRE2_UNSET && s > cb->subject_length) ||
        (e != PCRE2_UNSET && e > cb->subject_length))
      p3_finding("callout offset_vector pair %u is (%zu, %zu)", i,
        (size_t)s, (size_t)e);
    }
p3_check_mark("callout block", cb->mark);
if (cb->pattern_position > p3_pattern_length ||
    cb->next_item_length > p3_pattern_length - cb->pattern_position)
  p3_finding("callout pattern_position %zu + next_item_length %zu, "
    "pattern %zu", (size_t)cb->pattern_position,
    (size_t)cb->next_item_length, (size_t)p3_pattern_length);
if (cb->callout_string != NULL)
  {
  p3_touch(cb->callout_string, 0, cb->callout_string_length);
  if (cb->callout_string[cb->callout_string_length] != 0)
    p3_finding("callout string of length %zu is not NUL-terminated",
      (size_t)cb->callout_string_length);
  }
P3_LOG("callout block checked\n");
return p3_user_callout == NULL ? 0 : p3_user_callout(cb, p3_user_callout_data);
}

/* ------------------------------------------------------ serialization */

/* P3_STREAM_SPAN bytes that end at an unreadable page (p3_init), so a
decoder read one byte past a buffer placed against the end faults. */
#define P3_STREAM_SPAN (1u << 20)
static uint8_t *p3_stream_end;

/* cg_pcre2_serialize_decode_n_W, the width's, looked up by p3_init once the
preflight has found cg-pcre2's library. A link-time reference would carry a
CG_PCRE2_0 version need, which the loader refuses against Wolfi's
libpcre2-W before the preflight can say why. */
#define P3_DECODE_N_NAME \
  "cg_pcre2_serialize_decode_n_" P3_STR(PCRE2_CODE_UNIT_WIDTH)
static int32_t (*p3_decode_n_w)(pcre2_code **, int32_t, const uint8_t *,
  PCRE2_SIZE, pcre2_general_context *);

/* cg_pcre2_serialize_decode_n on the `n` bytes of `src`, copied against the
guard page; the codes it makes are freed. */
static void p3_decode_n(const uint8_t *src, PCRE2_SIZE n)
{
pcre2_code *out[1] = {NULL};
uint8_t *p = p3_stream_end - n;
int rc;
memcpy(p, src, n);
rc = p3_rc("cg_pcre2_serialize_decode_n",
  p3_decode_n_w(out, 1, p, n, p3_gctx));
if (rc > 1 || (rc == 1) != (out[0] != NULL))
  p3_finding("cg_pcre2_serialize_decode_n returned %d with code %p", rc,
    (void *)out[0]);
pcre2_code_free(out[0]);
}

/* A compiled code is encoded, then decoded with cg_pcre2_serialize_decode_n
from buffers that end at the guard page: the stream itself, the stream
cut short where the pattern's first byte says, and a copy with the
pattern's bytes XORed over it (header included) and its declared length
set from the pattern, so the decoder meets forged headers and records and
recompiles forged settings. A read past the buffer faults; INTERNAL is a
finding, as everywhere. */
static void p3_serialize(const pcre2_code *code, PCRE2_SPTR pattern,
  PCRE2_SIZE length)
{
uint8_t *bytes = NULL, *forged;
PCRE2_SIZE size = 0, i;
uint64_t declared;
if (p3_rc("pcre2_serialize_encode", pcre2_serialize_encode(&code, 1,
    &bytes, &size, p3_gctx)) != 1)
  return;
if (size <= P3_STREAM_SPAN)
  {
  p3_decode_n(bytes, size);
  if (length > 0) p3_decode_n(bytes, size - 1 - pattern[0] % size);
  forged = malloc(size);
  if (forged == NULL) abort();
  memcpy(forged, bytes, size);
  for (i = 0; i < length; i++) forged[(i * 7) % size] ^= pattern[i];
  declared = length > 0 && (pattern[0] & 1) ? UINT64_MAX - pattern[0] :
    (uint64_t)size + (length > 0 ? pattern[length - 1] % 3 : 0);
  if (size >= 28)
    for (i = 0; i < 8; i++) forged[20 + i] = (uint8_t)(declared >> (8 * i));
  p3_decode_n(forged, size);
  free(forged);
  }
pcre2_serialize_free(bytes);
}

/* ------------------------------------------------------------- copies */

/* Which copy an input exercises, from its pattern's bytes (p3_copy_mode):
0 keeps the original, 1 to 3 hand the harness a copy and free the
original. */
static unsigned p3_copy_kind;

/* Set by p3_copy for its last probe under the "mark-tail" selftest. */
static int p3_mark_fault;

#define P3_PROBE_PAIRS 16
#define P3_PROBE_MARK 256
typedef struct
  {
  int rc;
  PCRE2_SIZE ovector[2 * P3_PROBE_PAIRS];
  uint32_t pairs;
  PCRE2_UCHAR mark[P3_PROBE_MARK];
  PCRE2_SIZE mark_len;
  uint32_t mark_hash;
  int has_mark;
  uint32_t captures, backrefmax, namecount, allopts;
  } p3_probe_result;

static unsigned p3_copy_mode(PCRE2_SPTR pattern, PCRE2_SIZE length)
{
uint32_t h = 2166136261u;
for (PCRE2_SIZE i = 0; i < length; i++) h = (h ^ pattern[i]) * 16777619u;
return (h >> 13) & 3;
}

/* One match of the pattern's first 1000 bytes (the harness's subject),
under small limits, with match data from a copy of the general context
that is freed before the match, and a copy of a match context. */
static void p3_probe(const pcre2_code *code, PCRE2_SPTR subject,
  PCRE2_SIZE length, p3_probe_result *r)
{
pcre2_general_context *g;
pcre2_match_context *mc, *mcopy;
pcre2_match_data *md;
PCRE2_SIZE *ov;
PCRE2_SPTR mark;
memset(r, 0, sizeof *r);
if (length > 1000) length = 1000;
g = pcre2_general_context_copy(p3_gctx);
if (g == NULL) p3_finding("pcre2_general_context_copy returned NULL");
md = pcre2_match_data_create_from_pattern(code, g);
pcre2_general_context_free(g);
if (md == NULL) p3_finding("pcre2_match_data_create_from_pattern returned NULL");
mc = pcre2_match_context_create(p3_gctx);
if (mc == NULL) abort();
p3_rc("pcre2_set_match_limit", pcre2_set_match_limit(mc, 1000));
p3_rc("pcre2_set_depth_limit", pcre2_set_depth_limit(mc, 1000));
p3_rc("pcre2_set_heap_limit", pcre2_set_heap_limit(mc, 256));
mcopy = pcre2_match_context_copy(mc);
if (mcopy == NULL) p3_finding("pcre2_match_context_copy returned NULL");
pcre2_match_context_free(mc);
r->rc = p3_rc("pcre2_match", pcre2_match(code, subject, length, 0, 0, md,
  mcopy));
pcre2_match_context_free(mcopy);
r->pairs = pcre2_get_ovector_count(md);
if (r->pairs > P3_PROBE_PAIRS) r->pairs = P3_PROBE_PAIRS;
ov = pcre2_get_ovector_pointer(md);
if (r->rc >= 0 || r->rc == PCRE2_ERROR_PARTIAL)
  {
  uint32_t set = r->rc == PCRE2_ERROR_PARTIAL ? 1 :
    r->rc == 0 ? r->pairs : (uint32_t)r->rc;
  if (set > r->pairs) set = r->pairs;
  memcpy(r->ovector, ov, 2 * set * sizeof *ov);
  }
if (r->rc >= 0 || r->rc == PCRE2_ERROR_PARTIAL || r->rc == PCRE2_ERROR_NOMATCH)
  {
  mark = pcre2_get_mark(md);
  if (mark != NULL)
    {
    r->has_mark = 1;
    r->mark_len = mark[-1];
    /* Its first P3_PROBE_MARK units, and a hash of all of them: a mark
    has up to 255 units at 8 bits, so all of it is copied, and up to
    65535 at 16 and 32. */
    memcpy(r->mark, mark, (r->mark_len < P3_PROBE_MARK ? r->mark_len :
      P3_PROBE_MARK) * P3_UNIT);
    r->mark_hash = 2166136261u;
    for (PCRE2_SIZE i = 0; i < r->mark_len; i++)
      {
      uint32_t u = (uint32_t)mark[i];
      if (p3_mark_fault && i == P3_PROBE_MARK) u ^= 1;
      r->mark_hash = (r->mark_hash ^ u) * 16777619u;
      }
    if (P3_SELFTEST("mark-long") || P3_SELFTEST("mark-tail"))
      P3_LOG("probe read a mark of %zu units\n", (size_t)r->mark_len);
    }
  }
pcre2_match_data_free(md);
#define P3_INFO(key, field) \
  p3_rc("pcre2_pattern_info", pcre2_pattern_info(code, key, &r->field))
P3_INFO(PCRE2_INFO_CAPTURECOUNT, captures);
P3_INFO(PCRE2_INFO_BACKREFMAX, backrefmax);
P3_INFO(PCRE2_INFO_NAMECOUNT, namecount);
P3_INFO(PCRE2_INFO_ALLOPTIONS, allopts);
#undef P3_INFO
}

static int p3_is_limit(int rc)
{
return rc == PCRE2_ERROR_MATCHLIMIT || rc == PCRE2_ERROR_DEPTHLIMIT ||
  rc == PCRE2_ERROR_HEAPLIMIT;
}

/* A limit error on either side is no comparison, as in the differential
driver (ABI-004, ABI-013): cg-pcre2 can pick another engine on a later
call of the same pattern, which counts differently. */
static void p3_probe_compare(const char *what, const p3_probe_result *a,
  const p3_probe_result *b)
{
/* The pattern_info items come from the code, whatever engine ran, so
they are compared even then. */
if (p3_is_limit(a->rc) || p3_is_limit(b->rc))
  {
  if (a->captures != b->captures || a->backrefmax != b->backrefmax ||
      a->namecount != b->namecount || a->allopts != b->allopts)
    p3_finding("%s answers differently from the original after a limit "
      "error: captures %u vs %u, backrefmax %u vs %u, namecount %u vs %u, "
      "allopts %#x vs %#x", what, a->captures, b->captures, a->backrefmax,
      b->backrefmax, a->namecount, b->namecount, a->allopts, b->allopts);
  return;
  }
if (memcmp(a, b, sizeof *a) != 0)
  p3_finding("%s answers differently from the original: rc %d vs %d, "
    "ovector[0..2] (%zu, %zu) vs (%zu, %zu), captures %u vs %u", what,
    a->rc, b->rc, (size_t)a->ovector[0], (size_t)a->ovector[1],
    (size_t)b->ovector[0], (size_t)b->ovector[1], a->captures, b->captures);
}

/* pcre2_code_copy and pcre2_code_copy_with_tables (#1567). Each copy must
answer as the original. In modes 1 to 3 the original is freed, its
blocks are scribbled over (p3_free, and ASan's free fill for libc's
heap), the copy must still answer the same, and the harness gets the
copy: a copy that shares memory with the original then reads garbage. */
static pcre2_code *p3_copy(pcre2_code *code, PCRE2_SPTR pattern,
  PCRE2_SIZE length)
{
p3_probe_result orig, got;
pcre2_code *c1, *c2, *c3, *keep;
p3_probe(code, pattern, length, &orig);
c1 = pcre2_code_copy(code);
c2 = pcre2_code_copy_with_tables(code);
if (c1 == NULL || c2 == NULL)
  p3_finding("pcre2_code_copy%s returned NULL",
    c1 == NULL ? "" : "_with_tables");
p3_probe(c1, pattern, length, &got);
p3_probe_compare("pcre2_code_copy", &orig, &got);
p3_probe(c2, pattern, length, &got);
p3_probe_compare("pcre2_code_copy_with_tables", &orig, &got);
switch (p3_copy_kind)
  {
  case 0:
  pcre2_code_free(c1);
  pcre2_code_free(c2);
  return code;
  case 1:
  keep = c1;
  pcre2_code_free(c2);
  break;
  case 2:
  keep = c2;
  pcre2_code_free(c1);
  break;
  default:
  /* A copy of a copy with tables, made after that copy's original is
  gone. */
  pcre2_code_free(c1);
  pcre2_code_free(code);
  code = NULL;
  c3 = pcre2_code_copy(c2);
  if (c3 == NULL) p3_finding("pcre2_code_copy of a copy returned NULL");
  pcre2_code_free(c2);
  keep = c3;
  break;
  }
pcre2_code_free(code);
if (P3_SELFTEST("mark-tail"))
  {
  P3_LOG("changing unit %d of the copy's mark\n", P3_PROBE_MARK);
  p3_mark_fault = 1;
  }
p3_probe(keep, pattern, length, &got);
p3_mark_fault = 0;
if (P3_SELFTEST("copy"))
  {
  P3_LOG("changing the copy's answer\n");
  got.rc ^= 1;
  }
if (P3_SELFTEST("copy-limit") || P3_SELFTEST("copy-limit-info"))
  {
  P3_LOG("making the copy's probe hit the match limit\n");
  got.rc = PCRE2_ERROR_MATCHLIMIT;
  got.ovector[1] ^= 1;
  if (P3_SELFTEST("copy-limit-info")) got.captures++;
  }
p3_probe_compare("a copy whose original was freed", &orig, &got);
P3_LOG("copy kind %u checked\n", p3_copy_kind);
return keep;
}

/* ------------------------------------------- enumerate and convert */

typedef struct
  {
  PCRE2_SPTR pattern;
  PCRE2_SIZE length;
  int stop_at, seen;
  } p3_enum_state;

/* Each block's fields lie within the pattern, and its string is the
pattern's text at its offset (#1570). */
static int p3_enum_callout(pcre2_callout_enumerate_block *b, void *data)
{
p3_enum_state *st = data;
if (b->version != 0) p3_finding("callout enumerate block version %u", b->version);
if (b->pattern_position > st->length ||
    b->next_item_length > st->length - b->pattern_position)
  p3_finding("callout enumerate pattern_position %zu + next_item_length %zu, "
    "pattern %zu", (size_t)b->pattern_position, (size_t)b->next_item_length,
    (size_t)st->length);
if (b->callout_string != NULL)
  {
  if (b->callout_string_offset > st->length ||
      b->callout_string_length > st->length - b->callout_string_offset)
    p3_finding("callout enumerate string at %zu, length %zu, pattern %zu",
      (size_t)b->callout_string_offset, (size_t)b->callout_string_length,
      (size_t)st->length);
  p3_touch(b->callout_string, 0, b->callout_string_length);
  if (b->callout_string[b->callout_string_length] != 0)
    p3_finding("callout enumerate string of length %zu is not NUL-terminated",
      (size_t)b->callout_string_length);
  /* The pattern's text from its offset up to the closing delimiter, where
  a doubled delimiter stands for one. A string always follows (?C and its
  opening delimiter, so it never starts at 0. */
  if (b->callout_string_offset == 0)
    p3_finding("callout enumerate string at offset 0");
  PCRE2_UCHAR delim = st->pattern[b->callout_string_offset - 1];
  if (delim == '{') delim = '}';
  PCRE2_SIZE at = b->callout_string_offset;
  for (PCRE2_SIZE i = 0; i < b->callout_string_length; i++, at++)
    {
    if (at >= st->length || st->pattern[at] != b->callout_string[i])
      p3_finding("callout enumerate string differs from the pattern at %zu",
        (size_t)at);
    if (st->pattern[at] == delim)
      {
      if (at + 1 >= st->length || st->pattern[at + 1] != delim)
        p3_finding("callout enumerate string holds a lone closing delimiter "
          "at %zu", (size_t)at);
      at++;
      }
    }
  if (at >= st->length || st->pattern[at] != delim ||
      (at + 1 < st->length && st->pattern[at + 1] == delim))
    p3_finding("callout enumerate string of length %zu ends before its "
      "closing delimiter (at %zu)", (size_t)b->callout_string_length,
      (size_t)at);
  }
else
  {
  /* A numbered callout has no string: offset and length are 0. */
  if (b->callout_string_offset != 0 || b->callout_string_length != 0)
    p3_finding("callout enumerate numbered callout with string at %zu, "
      "length %zu", (size_t)b->callout_string_offset,
      (size_t)b->callout_string_length);
  if (b->callout_number > 255)
    p3_finding("callout enumerate number %u", b->callout_number);
  }
st->seen++;
/* A positive stop value: a negative one could read as an error code. */
return st->seen == st->stop_at ? st->seen : 0;
}

/* pcre2_callout_enumerate on a code: once to the end, then stopped at a
block the pattern's length picks, whose return value must come back. */
static void p3_enumerate(const pcre2_code *code, PCRE2_SPTR pattern,
  PCRE2_SIZE length)
{
p3_enum_state st = {pattern, length, 0, 0};
int rc = p3_rc("pcre2_callout_enumerate",
  pcre2_callout_enumerate(code, p3_enum_callout, &st));
int all = st.seen;
if (rc != 0) p3_finding("pcre2_callout_enumerate returned %d", rc);
if (all == 0) return;
st.stop_at = 1 + (int)(length % (PCRE2_SIZE)all);
st.seen = 0;
rc = p3_rc("pcre2_callout_enumerate",
  pcre2_callout_enumerate(code, p3_enum_callout, &st));
if (rc != st.stop_at || st.seen != st.stop_at)
  p3_finding("pcre2_callout_enumerate stopped at block %d returned %d after "
    "%d blocks", st.stop_at, rc, st.seen);
}

/* pcre2_pattern_convert on the input (#1570): a hash of the pattern picks
the conversion (POSIX basic or extended, or one of the glob forms, with
PCRE2_CONVERT_UTF or not) and, for globs, an escape and separator from
the pattern's last two units, set on a copy of a convert context. The
output goes to an allocated buffer, then to caller buffers of 0 units,
one unit short and exactly the length with its NUL, each followed by
guard bytes; the lengths must agree, and the converted pattern is
compiled. */
static void p3_convert(PCRE2_SPTR pattern, PCRE2_SIZE length)
{
static const uint32_t types[] = {PCRE2_CONVERT_POSIX_BASIC,
  PCRE2_CONVERT_POSIX_EXTENDED, PCRE2_CONVERT_GLOB,
  PCRE2_CONVERT_GLOB_NO_WILD_SEPARATOR, PCRE2_CONVERT_GLOB_NO_STARSTAR};
uint32_t h = 2166136261u, options;
pcre2_convert_context *cc, *copy = NULL;
PCRE2_UCHAR *out = NULL, *buf;
PCRE2_SIZE len = 0, need = 0, size;
int rc;
for (PCRE2_SIZE i = 0; i < length; i++) h = (h ^ pattern[i]) * 16777619u;
options = types[h % 5] | ((h >> 8) & 1 ? PCRE2_CONVERT_UTF : 0);
cc = pcre2_convert_context_create(p3_gctx);
if (cc == NULL) abort();
if ((options & PCRE2_CONVERT_GLOB) != 0 && length >= 2)
  {
  (void)p3_rc("pcre2_set_glob_escape",
    pcre2_set_glob_escape(cc, pattern[length - 1]));
  (void)p3_rc("pcre2_set_glob_separator",
    pcre2_set_glob_separator(cc, pattern[length - 2]));
  }
if ((h >> 9) & 1)
  {
  copy = pcre2_convert_context_copy(cc);
  if (copy == NULL) p3_finding("pcre2_convert_context_copy returned NULL");
  pcre2_convert_context_free(cc);
  cc = copy;
  }
rc = p3_rc("pcre2_pattern_convert", pcre2_pattern_convert(pattern, length,
  options, &out, &len, cc));
if (rc != 0)
  {
  if (out != NULL) p3_finding("pcre2_pattern_convert failed (%d) with output", rc);
  if (len > length)
    p3_finding("pcre2_pattern_convert error offset %zu, pattern %zu",
      (size_t)len, (size_t)length);
  pcre2_convert_context_free(cc);
  return;
  }
if (out == NULL || out[len] != 0)
  p3_finding("pcre2_pattern_convert output of %zu units is %s", (size_t)len,
    out == NULL ? "NULL" : "not NUL-terminated");
p3_touch(out, 0, len);
/* The length alone (a NULL buffer). */
rc = p3_rc("pcre2_pattern_convert", pcre2_pattern_convert(pattern, length,
  options, NULL, &need, cc));
if (rc != 0 || need != len)
  p3_finding("pcre2_pattern_convert without a buffer: %d, %zu units, not %zu",
    rc, (size_t)need, (size_t)len);
/* Caller buffers: none, one unit short of the NUL, exact. */
for (int k = 0; k < 3; k++)
  {
  size = k == 0 ? 0 : k == 1 ? len : len + 1;
  /* Guard bytes always (p3_guarded drops them for the overrun selftest). */
  buf = malloc(size * P3_UNIT + P3_GUARD);
  if (buf == NULL) abort();
  memset(buf, P3_GUARD_BYTE, size * P3_UNIT + P3_GUARD);
  PCRE2_UCHAR *bp = buf;
  need = size;
  rc = p3_rc("pcre2_pattern_convert", pcre2_pattern_convert(pattern,
    length, options, &bp, &need, cc));
  p3_check_guard("pcre2_pattern_convert", buf, size);
  if (k < 2 && rc != PCRE2_ERROR_NOMEMORY)
    p3_finding("pcre2_pattern_convert into %zu units for %zu returned %d",
      (size_t)size, (size_t)len, rc);
  if (k < 2 && need > length)
    p3_finding("pcre2_pattern_convert into %zu units: error offset %zu, "
      "pattern %zu", (size_t)size, (size_t)need, (size_t)length);
  if (k == 2 && (rc != 0 || need != len || memcmp(buf, out, (len + 1) * P3_UNIT) != 0))
    p3_finding("pcre2_pattern_convert into an exact buffer: %d, %zu units",
      rc, (size_t)need);
  free(buf);
  }
  {
  int err;
  PCRE2_SIZE off;
  pcre2_code *code = pcre2_compile(out, len,
    (options & PCRE2_CONVERT_UTF) ? PCRE2_UTF : 0, &err, &off, NULL);
  if (code == NULL) p3_rc("pcre2_compile", err);
  pcre2_code_free(code);
  }
pcre2_converted_pattern_free(out);
pcre2_convert_context_free(cc);
}

/* --------------------------------------------------------- JIT stacks */

/* The JIT stack an input's match context takes (#1566), from its
pattern's bytes (p3_stack_mode): 0 none, 1 a small one,
pcre2_jit_stack_create(1, 1), 2 a large one (32 KiB growing to 1 MiB),
3 the large one through a callback, which must get its data pointer
back. Each comes from the tracking general context and is freed by
p3_end_input() after the harness frees the match context, as consumers
free it; the end-of-input count then checks that it was freed. */
static unsigned p3_stack_kind;
static pcre2_jit_stack *p3_jit_stack;
static unsigned long p3_stack_calls;

static unsigned p3_stack_mode(PCRE2_SPTR pattern, PCRE2_SIZE length)
{
return (p3_copy_mode(pattern, length) ^ (uint32_t)length) & 3;
}

static pcre2_jit_stack *p3_stack_callback(void *data)
{
if (data != (void *)&p3_jit_stack)
  p3_finding("JIT stack callback called with data %p, not %p", data,
    (void *)&p3_jit_stack);
p3_stack_calls++;
return p3_jit_stack;
}

static pcre2_match_context *p3_match_context_create(void)
{
pcre2_match_context *mc = pcre2_match_context_create(p3_gctx);
if (mc == NULL || p3_stack_kind == 0 || p3_jit_stack != NULL) return mc;
p3_jit_stack = p3_stack_kind == 1 ?
  pcre2_jit_stack_create(1, 1, p3_gctx) :
  pcre2_jit_stack_create(32 * 1024, 1024 * 1024, p3_gctx);
if (p3_jit_stack == NULL)
  p3_finding("pcre2_jit_stack_create returned NULL");
if (p3_stack_kind == 3)
  pcre2_jit_stack_assign(mc, p3_stack_callback, &p3_jit_stack);
else
  pcre2_jit_stack_assign(mc, NULL, p3_jit_stack);
P3_LOG("JIT stack kind %u assigned\n", p3_stack_kind);
return mc;
}

/* --------------------------------------------------------- wrappers */

static pcre2_code *p3_compile(PCRE2_SPTR pattern, PCRE2_SIZE length,
  uint32_t options, int *errorcode, PCRE2_SIZE *erroroffset,
  pcre2_compile_context *ccontext)
{
pcre2_code *code;
pcre2_compile_context *cc = ccontext;
p3_pattern_length = length;
p3_copy_kind = p3_copy_mode(pattern, length);
p3_stack_kind = p3_stack_mode(pattern, length);
if (P3_SELFTEST("jitstack")) p3_stack_kind = 3;
if (P3_SELFTEST("jitstack-leak")) p3_stack_kind = 2;
if (P3_SELFTEST("copy") || P3_SELFTEST("copy-limit") ||
    P3_SELFTEST("copy-limit-info") || P3_SELFTEST("mark-long") ||
    P3_SELFTEST("mark-tail"))
  p3_copy_kind = 1;
/* Outside mode 0, the compile runs on a copy of the harness's context,
freed before the code is used, and once more on the context itself as
the copy's oracle. */
if (p3_copy_kind != 0 && ccontext != NULL)
  {
  cc = pcre2_compile_context_copy(ccontext);
  if (cc == NULL) p3_finding("pcre2_compile_context_copy returned NULL");
  }
code = pcre2_compile(pattern, length, options, errorcode, erroroffset,
  cc);
if (cc != ccontext)
  {
  /* The oracle for the context copy: the same compile on the harness's
  own context must give the same answer. */
  int err2 = 0;
  PCRE2_SIZE off2 = 0;
  pcre2_code *ref = pcre2_compile(pattern, length, options, &err2, &off2,
    ccontext);
  pcre2_compile_context_free(cc);
  if ((ref == NULL) != (code == NULL) ||
      (code == NULL && (err2 != *errorcode || off2 != *erroroffset)))
    p3_finding("compiling on a pcre2_compile_context_copy gives %d at %zu, "
      "on the original %d at %zu", code == NULL ? *errorcode : 0,
      code == NULL ? (size_t)*erroroffset : 0, ref == NULL ? err2 : 0,
      ref == NULL ? (size_t)off2 : 0);
  if (ref != NULL && code != NULL)
    {
    p3_probe_result a, b;
    p3_probe(ref, pattern, length, &a);
    p3_probe(code, pattern, length, &b);
    p3_probe_compare("a code compiled on a pcre2_compile_context_copy", &a, &b);
    }
  pcre2_code_free(ref);
  }
p3_convert(pattern, length);
if (code == NULL) p3_rc("pcre2_compile", *errorcode);
else
  {
  p3_serialize(code, pattern, length);
  p3_enumerate(code, pattern, length);
  code = p3_copy(code, pattern, length);
  }
return code;
}

static int p3_match(const pcre2_code *code, PCRE2_SPTR subject,
  PCRE2_SIZE length, PCRE2_SIZE start, uint32_t options,
  pcre2_match_data *md, pcre2_match_context *mcontext)
{
int rc;
pcre2_match_context *mc = mcontext;
p3_subject = subject;
p3_subject_length = length;
/* Outside copy mode 0, the match runs on a copy of the harness's match
context (its callout and limits included). */
if (p3_copy_kind != 0 && mcontext != NULL)
  {
  mc = pcre2_match_context_copy(mcontext);
  if (mc == NULL) p3_finding("pcre2_match_context_copy returned NULL");
  }
rc = pcre2_match(code, subject, length, start, options, md, mc);
if (mc != mcontext) pcre2_match_context_free(mc);
if (P3_SELFTEST("internal"))
  {
  P3_LOG("pcre2_match returned %d; reporting PCRE2_ERROR_INTERNAL\n", rc);
  rc = PCRE2_ERROR_INTERNAL;
  }
p3_rc("pcre2_match", rc);
p3_after_match(code, subject, length, options, rc, md, mcontext);
return rc;
}

/* The harness's workspace is a stack array; this one is on the heap with
guard words after it. */
static int p3_dfa_match(const pcre2_code *code, PCRE2_SPTR subject,
  PCRE2_SIZE length, PCRE2_SIZE start, uint32_t options,
  pcre2_match_data *md, pcre2_match_context *mcontext, int *workspace,
  PCRE2_SIZE wscount)
{
int rc, *ws;
(void)workspace;
if (wscount > SIZE_MAX / sizeof(int) - P3_GUARD_WORDS) abort();
ws = malloc((wscount + P3_GUARD_WORDS) * sizeof(int));
if (ws == NULL) abort();
for (size_t i = 0; i < P3_GUARD_WORDS; i++)
  ws[wscount + i] = (int)P3_GUARD_WORD;
p3_subject = subject;
p3_subject_length = length;
rc = p3_rc("pcre2_dfa_match", pcre2_dfa_match(code, subject, length,
  start, options, md, mcontext, ws, wscount));
if (P3_SELFTEST("workspace"))
  {
  P3_LOG("writing the first guard word after the DFA workspace\n");
  ((volatile int *)ws)[wscount] = 0;
  }
for (size_t i = 0; i < P3_GUARD_WORDS; i++)
  if (ws[wscount + i] != (int)P3_GUARD_WORD)
    p3_finding("pcre2_dfa_match wrote past its %zu-int workspace (word %zu)",
      (size_t)wscount, i);
free(ws);
P3_LOG("DFA workspace checked\n");
p3_check_ovector("pcre2_dfa_match", rc, md, subject, length);
return rc;
}

static int p3_set_callout(pcre2_match_context *mcontext,
  int (*callout)(pcre2_callout_block *, void *), void *data)
{
p3_user_callout = callout;
p3_user_callout_data = data;
return p3_rc("pcre2_set_callout",
  pcre2_set_callout(mcontext, p3_callout, NULL));
}

/* pcre2.h maps each generic name to its width's function (pcre2_compile_8
at 8 bits) with an object-like macro; these replace the ones the harness
calls, and P3_RAW names the width's function itself. The general context
argument (always NULL in the harness) becomes the tracking one. */
#undef pcre2_compile
#undef pcre2_match
#undef pcre2_dfa_match
#undef pcre2_jit_compile
#undef pcre2_pattern_info
#undef pcre2_set_callout
#undef pcre2_set_match_limit
#undef pcre2_set_depth_limit
#undef pcre2_set_max_pattern_compiled_length
#undef pcre2_compile_context_create
#undef pcre2_match_context_create
#undef pcre2_match_data_create
#define pcre2_compile p3_compile
#define pcre2_match p3_match
#define pcre2_dfa_match p3_dfa_match
#define pcre2_set_callout p3_set_callout
#define pcre2_jit_compile(...) \
  p3_rc("pcre2_jit_compile", P3_RAW(pcre2_jit_compile)(__VA_ARGS__))
#define pcre2_pattern_info(...) \
  p3_rc("pcre2_pattern_info", P3_RAW(pcre2_pattern_info)(__VA_ARGS__))
#define pcre2_set_match_limit(...) \
  p3_rc("pcre2_set_match_limit", P3_RAW(pcre2_set_match_limit)(__VA_ARGS__))
#define pcre2_set_depth_limit(...) \
  p3_rc("pcre2_set_depth_limit", P3_RAW(pcre2_set_depth_limit)(__VA_ARGS__))
#define pcre2_set_max_pattern_compiled_length(...) \
  p3_rc("pcre2_set_max_pattern_compiled_length", \
    P3_RAW(pcre2_set_max_pattern_compiled_length)(__VA_ARGS__))
#define pcre2_compile_context_create(g) \
  ((void)(g), P3_RAW(pcre2_compile_context_create)(p3_gctx))
#define pcre2_match_context_create(g) \
  ((void)(g), p3_match_context_create())
#define pcre2_match_data_create(n, g) \
  ((void)(g), P3_RAW(pcre2_match_data_create)((n), p3_gctx))

/* ---------------------------------------------------- start and end */

/* From LLVMFuzzerInitialize: the library must be cg-pcre2's. */
static void p3_init(void)
{
/* The version comes in code units of the width, terminator included. */
PCRE2_UCHAR units[256];
char version[256] = "";
Dl_info info;
const char *path = "?";
int rc = pcre2_config(PCRE2_CONFIG_VERSION, NULL);
if (rc > 0 && (size_t)rc <= sizeof(units) / sizeof(units[0]))
  rc = pcre2_config(PCRE2_CONFIG_VERSION, units);
else
  rc = -1;
for (int i = 0; rc > 0 && i < rc && i < (int)sizeof(version) - 1 && units[i] != 0; i++)
  version[i] = P3_UNIT == 1 || units[i] < 0x80 ? (char)units[i] : '?';
if (dladdr((void *)pcre2_config, &info) != 0 && info.dli_fname != NULL)
  path = info.dli_fname;
if (rc < 0 || strstr(version, "(cg)") == NULL)
  {
  fprintf(stderr, "cg-pcre2-abi: %s reports version \"%s\": not cg-pcre2, "
    "refusing to run (is LD_LIBRARY_PATH set to cg-pcre2's library?)\n", path,
    version);
  _exit(1);
  }
if (getenv("CG_PCRE2_ABI_PREFLIGHT") != NULL)
  {
  printf("cg-pcre2-abi: %s from %s\n", version, path);
  _exit(0);
  }
*(void **)(&p3_decode_n_w) = dlsym(RTLD_DEFAULT, P3_DECODE_N_NAME);
if (p3_decode_n_w == NULL)
  {
  fprintf(stderr, "cg-pcre2-abi: %s has no " P3_DECODE_N_NAME "\n", path);
  _exit(1);
  }
p3_gctx = pcre2_general_context_create(p3_malloc, p3_free,
  &p3_memory_data);
if (p3_gctx == NULL) abort();
p3_baseline = p3_live;
  {
  size_t page = (size_t)sysconf(_SC_PAGESIZE);
  uint8_t *map = mmap(NULL, P3_STREAM_SPAN + page, PROT_READ | PROT_WRITE,
    MAP_PRIVATE | MAP_ANONYMOUS, -1, 0);
  if (map == MAP_FAILED ||
      mprotect(map + P3_STREAM_SPAN, page, PROT_NONE) != 0)
    abort();
  p3_stream_end = map + P3_STREAM_SPAN;
  }
}

/* cg-pcre2 keeps a per-thread cache of the patterns its match data and
matches resolve, and drops the entries of freed codes only at the
thread's next lookup. Left alone, the next input would free this one's
patterns, and libFuzzer, which checks an input for leaks only where it
makes more mallocs than frees, would skip a leaking input. One lookup on
a throwaway code drops them within this input; the throwaway's own
entry, dropped by the next input's flush, is the same size each time. */
static void p3_flush_code_cache(void)
{
static const PCRE2_UCHAR x[] = {'x', 0};
int err;
PCRE2_SIZE off;
pcre2_code *c = P3_RAW(pcre2_compile)(x, 1, 0, &err, &off, NULL);
pcre2_match_data *md;
if (c == NULL) abort();
md = pcre2_match_data_create_from_pattern(c, NULL);
if (md == NULL) abort();
pcre2_match_data_free(md);
pcre2_code_free(c);
}

/* At the end of each input: every block the input allocated is freed. */
static void p3_end_input(void)
{
p3_flush_code_cache();
if (p3_jit_stack != NULL)
  {
  P3_LOG("JIT stack callback called %lu times\n", p3_stack_calls);
  if (P3_SELFTEST("jitstack-leak"))
    P3_LOG("not freeing the JIT stack\n");
  else
    pcre2_jit_stack_free(p3_jit_stack);
  p3_jit_stack = NULL;
  p3_stack_calls = 0;
  }
#ifdef CG_PCRE2_ABI_SELFTEST
if (P3_SELFTEST("foreign"))
  {
  /* A zeroed header, so the check reads initialised memory. */
  p3_hdr *h = calloc(2, sizeof(p3_hdr));
  if (h == NULL) abort();
  P3_LOG("freeing a malloc'd block through the tracking allocator\n");
  p3_free(h + 1, &p3_memory_data);
  }
if (P3_SELFTEST("memdata"))
  {
  void *b = p3_malloc(1, &p3_memory_data);
  if (b == NULL) abort();
  P3_LOG("freeing a block with the wrong memory_data\n");
  p3_free(b, NULL);
  }
if (P3_SELFTEST("lsan"))
  {
  void *volatile lost = malloc(64);
  P3_LOG("leaking a 64-byte malloc\n");
  lost = NULL;
  (void)lost;
  }
#endif
if (p3_live != p3_baseline)
  p3_finding("%ld general context block(s) not freed at the end of the "
    "input", p3_live - p3_baseline);
}

#endif /* CG_PCRE2_ABI_H */
