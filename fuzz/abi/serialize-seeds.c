/* serialize-seeds.c: the serialize target's seeds (fuzz/abi/README.md,
"The serialize target"), included by serialize.c. The target writes them
when CG_PCRE2_SERIALIZE_SEEDS=OUT is set (CG_PCRE2_SERIALIZE_FROM=ABI-SEEDS,
CG_PCRE2_SERIALIZE_PATTERNS=PATTERNS), then exits: so the streams come
from the library it fuzzes, carry its build id and decode lazily, and no
other process loads the instrumented library, which needs libFuzzer.

The patterns: each fuzzsupport seed in directory ABI-SEEDS (seeds.c's
output at the target's width: 8 bytes of options, then the pattern's code
units) compiled with its compile options, and each line of PATTERNS (each
byte a code unit at 16 and 32 bits) anchored as ^LINE$ and compiled with
PCRE2_DOTALL, as libselinux compiles a file_contexts spec (once more
with PCRE2_EXTRA_MATCH_LINE, so a stream carries extra options). Each
pattern that compiles gives:
  - its one-code stream from pcre2_serialize_encode (the one-code path),
    that stream cut short, and that stream with one bit flipped;
  - from a PATTERNS line, also the stream rewritten as format version 1
    (no facts: recompiled on decode) and with its build id changed
    (facts ignored: recompiled on decode). Each of those must decode to a
    code with the original's options and capture count, or the writer
    exits 1: a rewrite that measured the pattern in bytes at 16 or 32
    bits would leave a stream neither library decodes.
Each run of 2 to 4 consecutive patterns also gives a multi-code stream
(the lazy decode of several codes), cut short and bit-flipped too.

An output is the target's 4 bytes of settings (byte 0 the number of codes
to ask for) and the stream, named after a hash of its bytes. */

#include <dirent.h>
#include <errno.h>
#include <fcntl.h>

#define MAX_SEED (1u << 20)
#define MAX_STREAM (4096 - 4) /* ci/fuzz-abi.sh's -max_len, less settings */
#define HEADER 28
#define FIXED 52 /* one code record before its pattern */

#define ALLOWED_COMPILE_OPTIONS \
  (PCRE2_ANCHORED|PCRE2_ALLOW_EMPTY_CLASS|PCRE2_ALT_BSUX|PCRE2_ALT_CIRCUMFLEX| \
   PCRE2_ALT_EXTENDED_CLASS|PCRE2_ALT_VERBNAMES|PCRE2_AUTO_CALLOUT| \
   PCRE2_CASELESS|PCRE2_DOLLAR_ENDONLY|PCRE2_DOTALL|PCRE2_DUPNAMES| \
   PCRE2_ENDANCHORED|PCRE2_EXTENDED|PCRE2_EXTENDED_MORE|PCRE2_FIRSTLINE| \
   PCRE2_MATCH_UNSET_BACKREF|PCRE2_MULTILINE|PCRE2_NEVER_BACKSLASH_C| \
   PCRE2_NO_AUTO_CAPTURE|PCRE2_NO_AUTO_POSSESS|PCRE2_NO_DOTSTAR_ANCHOR| \
   PCRE2_NO_START_OPTIMIZE|PCRE2_UCP|PCRE2_UNGREEDY|PCRE2_USE_OFFSET_LIMIT| \
   PCRE2_UTF)

static const char *out_dir;
static size_t written;
static pcre2_code *window[4];
static int in_window;
static size_t recompiled;

static uint64_t fnv(const uint8_t *p, size_t n)
{
uint64_t h = 0xcbf29ce484222325ULL;
for (size_t i = 0; i < n; i++) { h ^= p[i]; h *= 0x100000001b3ULL; }
return h;
}

static void put64(uint8_t *p, uint64_t v)
{
for (int i = 0; i < 8; i++) p[i] = (uint8_t)(v >> (8 * i));
}

static uint64_t get64(const uint8_t *p)
{
uint64_t v = 0;
for (int i = 7; i >= 0; i--) v = v << 8 | p[i];
return v;
}

static void write_seed(uint8_t ask, const uint8_t *s, size_t n)
{
static uint8_t buf[MAX_STREAM + 4];
char path[4096];
FILE *f;
int fd;
if (n > MAX_STREAM) return;
buf[0] = ask; buf[1] = 0; buf[2] = 0; buf[3] = 0;
memcpy(buf + 4, s, n);
if ((size_t)snprintf(path, sizeof(path), "%s/ser-%016llx", out_dir,
    (unsigned long long)fnv(buf, n + 4)) >= sizeof(path)) return;
/* Mode 0644: open(2) rather than fopen, which creates with 0666. */
fd = open(path, O_WRONLY | O_CREAT | O_TRUNC, 0644);
f = fd < 0 ? NULL : fdopen(fd, "wb");
if (f == NULL || fwrite(buf, 1, n + 4, f) != n + 4 || fclose(f) != 0)
  {
  fprintf(stderr, "serialize-seeds: %s: %s\n", path, strerror(errno));
  exit(1);
  }
written++;
}

/* The stream, cut short and with one bit flipped, at places its hash
picks. */
static void write_variants(uint8_t ask, const uint8_t *s, size_t n)
{
static uint8_t flipped[MAX_STREAM];
uint64_t h = fnv(s, n);
write_seed(ask, s, n);
if (n > MAX_STREAM) return;
write_seed(ask, s, (size_t)(h % n));
memcpy(flipped, s, n);
flipped[(h >> 16) % n] ^= (uint8_t)(1u << ((h >> 8) & 7));
write_seed(ask, flipped, n);
}

/* Stream s, which must decode to one code with orig's pattern (the
`plen` units at `pat` of orig's stream), options and capture count. */
static void check_decodes(const uint8_t *s, const pcre2_code *orig,
  const uint8_t *pat, uint64_t plen, const char *what)
{
pcre2_code *c = NULL;
uint8_t *again = NULL;
PCRE2_SIZE size = 0;
uint32_t a = 0, b = 0, ca = 0, cb = 0;
int32_t rc = pcre2_serialize_decode(&c, 1, s, NULL);
if (rc != 1)
  {
  fprintf(stderr, "serialize-seeds: a %s stream does not decode (%d)\n",
    what, (int)rc);
  exit(1);
  }
pcre2_pattern_info(orig, PCRE2_INFO_ALLOPTIONS, &a);
pcre2_pattern_info(c, PCRE2_INFO_ALLOPTIONS, &b);
pcre2_pattern_info(orig, PCRE2_INFO_CAPTURECOUNT, &ca);
pcre2_pattern_info(c, PCRE2_INFO_CAPTURECOUNT, &cb);
if (a != b || ca != cb)
  {
  fprintf(stderr, "serialize-seeds: a %s stream decodes to another code "
    "(options %#x vs %#x, captures %u vs %u)\n", what, a, b, ca, cb);
  exit(1);
  }
/* Its pattern, from its own stream. */
if (pcre2_serialize_encode((const pcre2_code **)&c, 1, &again, &size, NULL)
    != 1 || size < HEADER + 1 + FIXED + plen * P3_UNIT ||
    get64(again + HEADER + 1 + FIXED - 8) != plen ||
    memcmp(again + HEADER + 1 + FIXED, pat, (size_t)plen * P3_UNIT) != 0)
  {
  fprintf(stderr, "serialize-seeds: a %s stream decodes to another "
    "pattern\n", what);
  exit(1);
  }
pcre2_serialize_free(again);
pcre2_code_free(c);
recompiled++;
}

/* A one-code stream as version 1 (records only), and with its build id
changed. Built-in tables only. */
static void write_other_builds(const uint8_t *s, size_t n,
  const pcre2_code *orig)
{
static uint8_t v[MAX_STREAM];
uint64_t plen;
size_t end;
if (n > MAX_STREAM || n < HEADER + 1 + FIXED || s[HEADER] != 0) return;
plen = get64(s + HEADER + 1 + FIXED - 8); /* in code units */
if (plen > n / P3_UNIT) return;
end = HEADER + 1 + FIXED + (size_t)plen * P3_UNIT;
if (end + 8 > n) return;
memcpy(v, s, n);
v[end] ^= 1; /* the build id's low byte */
check_decodes(v, orig, s + HEADER + 1 + FIXED, plen, "other-build");
write_seed(1, v, n);
v[end] ^= 1;
v[8] = 1; v[9] = 0; v[10] = 0; v[11] = 0;
put64(v + 20, end);
check_decodes(v, orig, s + HEADER + 1 + FIXED, plen, "version-1");
write_seed(1, v, end);
}

static void encode(pcre2_code **codes, int count, int other_builds)
{
uint8_t *bytes = NULL;
PCRE2_SIZE size = 0;
if (pcre2_serialize_encode((const pcre2_code **)codes, count, &bytes,
    &size, NULL) != count)
  return;
write_variants((uint8_t)count, bytes, size);
if (count > 1) write_variants((uint8_t)(count - 1), bytes, size);
if (other_builds) write_other_builds(bytes, size, codes[0]);
pcre2_serialize_free(bytes);
}

/* One compiled pattern of `len` code units: its own stream, then the
window of recent ones. */
static void add(PCRE2_SPTR pattern, size_t len, uint32_t options,
  uint32_t extra, int other_builds)
{
int err;
PCRE2_SIZE off;
pcre2_compile_context *cc = P3_RAW(pcre2_compile_context_create)(NULL);
pcre2_code *code;
if (cc == NULL) abort();
if (extra != 0) pcre2_set_compile_extra_options(cc, extra);
code = P3_RAW(pcre2_compile)(pattern, len, options, &err, &off, cc);
pcre2_compile_context_free(cc);
if (code == NULL) return;
encode(&code, 1, other_builds);
window[in_window++] = code;
if (in_window == (int)(2 + written % 3) || in_window == 4)
  {
  encode(window, in_window, 0);
  for (int i = 0; i < in_window; i++) pcre2_code_free(window[i]);
  in_window = 0;
  }
}

static void from_abi_seeds(const char *dir)
{
/* Aligned, so the code units after the 8 option bytes are too. */
static union { uint64_t align; uint8_t b[MAX_SEED]; } inbuf;
uint8_t *in = inbuf.b;
DIR *d = opendir(dir);
struct dirent *e;
if (d == NULL)
  {
  fprintf(stderr, "serialize-seeds: %s: %s\n", dir, strerror(errno));
  exit(1);
  }
while ((e = readdir(d)) != NULL)
  {
  char path[4096];
  FILE *f;
  size_t n;
  uint64_t options;
  if (e->d_name[0] == '.') continue;
  if ((size_t)snprintf(path, sizeof(path), "%s/%s", dir, e->d_name) >=
      sizeof(path)) continue;
  f = fopen(path, "rb");
  if (f == NULL) continue;
  n = fread(in, 1, sizeof(inbuf.b), f);
  fclose(f);
  if (n < 8) continue;
  memcpy(&options, in, 8);
  add((PCRE2_SPTR)(in + 8), (n - 8) / P3_UNIT,
    (uint32_t)(options >> 32) & ALLOWED_COMPILE_OPTIONS, 0, 0);
  }
closedir(d);
}

/* The `n` bytes of `s` as code units, one unit a byte. */
static PCRE2_SPTR widen(const char *s, size_t n)
{
static PCRE2_UCHAR units[4100];
for (size_t i = 0; i < n && i < sizeof(units) / sizeof(units[0]); i++)
  units[i] = (uint8_t)s[i];
return units;
}

static void from_patterns(const char *file)
{
char line[4096], anchored[4100];
FILE *f = fopen(file, "r");
if (f == NULL)
  {
  fprintf(stderr, "serialize-seeds: %s: %s\n", file, strerror(errno));
  exit(1);
  }
while (fgets(line, sizeof(line), f) != NULL)
  {
  size_t n = strcspn(line, "\n");
  line[n] = 0;
  if (n == 0 || line[0] == '#') continue;
  n = (size_t)snprintf(anchored, sizeof(anchored), "^%s$", line);
  if (n >= sizeof(anchored)) n = sizeof(anchored) - 1;
  add(widen(anchored, n), n, PCRE2_DOTALL, 0, 1);
  add(widen(line, strlen(line)), strlen(line), PCRE2_DOTALL,
    PCRE2_EXTRA_MATCH_LINE, 1);
  }
fclose(f);
}

static void write_seeds(const char *abi_seeds, const char *patterns,
  const char *out)
{
out_dir = out;
from_patterns(patterns);
from_abi_seeds(abi_seeds);
if (in_window > 0) encode(window, in_window, 0);
for (int i = 0; i < in_window; i++) pcre2_code_free(window[i]);
printf("serialize-seeds: %zu seeds written into %s\n", written, out_dir);
printf("serialize-seeds: %zu version-1 and other-build streams decode\n",
  recompiled);
}
