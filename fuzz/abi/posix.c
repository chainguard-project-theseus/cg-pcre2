/* posix.c: the POSIX wrapper target (#1568, fuzz/abi/README.md "The POSIX
target").

frr (as-path access lists), mariadb's tools, tig (search) and xterm
(charClass and selection regexes) call pcre2_regcomp, pcre2_regexec,
pcre2_regerror and pcre2_regfree on patterns from users and
configuration files. This target runs each input through two wrappers
over the same engine, cg-pcre2's libpcre2-8.so.0:

  - cg-pcre2's libpcre2-posix.so.3, linked (-lpcre2-posix);
  - upstream's, Wolfi's /usr/lib/libpcre2-posix.so.3, loaded with dlopen.
    Its libpcre2-8.so.0 need resolves to the cg-pcre2 library already
    loaded, which the preflight checks, so the two differ only in the
    wrapper: option mapping, nmatch and REG_STARTEND handling, re_nsub
    and the regerror texts.

Built with -fsanitize=fuzzer,address,undefined, as the harness is, and it
includes cg-pcre2-abi.h for the preflight and the findings. A finding:
the two wrappers return different results, or one writes past the
regmatch_t array or the regerror buffer (guard entries and bytes, since
cg-pcre2's library is not ASan-instrumented). LeakSanitizer reports a
regex_t that regfree leaves allocated. An engine error both wrappers
map to the same REG_* code is not seen here: the engine is the other
targets'.

Input: 8 bytes of settings, the pattern, the subject.
  bytes 0-1  regcomp cflags (little-endian), masked to the defined bits
  byte 2     eflags: bit 0 REG_NOTBOL, 1 REG_NOTEOL, 2 REG_NOTEMPTY,
             3 REG_STARTEND; bits 4-7, n, pick two more regerror codes,
             n - 1 and n + 15 (-1 to 30 between them)
  byte 3     nmatch (0 to 255); 0 without REG_STARTEND passes a NULL
             pmatch
  byte 4     REG_STARTEND rm_so, at most the subject's length
  byte 5     REG_STARTEND: the units cut from the subject's end
  bytes 6-7  the pattern's length (little-endian), at most what follows;
             with REG_PEND, re_endp marks its end (NULs inside are
             pattern units); without, it ends at its first NUL
  then       the pattern, then the subject; an empty subject is the
             pattern again (as upstream's harness matches the pattern)

Each input: regcomp on both; rc, re_nsub and re_erroffset compared. On
success, regexec on both with the same eflags, nmatch and pmatch
(prefilled), and the rc and the whole array compared. regerror on both
for the regcomp code, the regexec code and byte 2's two codes (unknown
codes included), each with the regex_t regcomp filled in and with NULL,
into buffers of 0 units, half the needed size and exactly the needed
size, each followed by guard bytes; sizes and texts compared. Then
regfree on both.

The upstream behaviours ABI-016 names (docs/abi-changes.md) are left out
because they are undefined there: REG_STARTEND offsets are in order and
within the subject, the subject is NUL-terminated, the error buffer is
never NULL with a nonzero size. */

#define PCRE2_CODE_UNIT_WIDTH 8
#include <stdarg.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
/* cg-pcre2-abi.h's wrappers serve the harness; this target uses its
preflight and findings only. */
#pragma clang diagnostic ignored "-Wunused-function"
#include "cg-pcre2-abi.h"
#include <pcre2posix.h>

#define POSIX_REF "/usr/lib/libpcre2-posix.so.3"
#define P3_PM_GUARD 4
#define P3_PM_FILL 0x5A5A5A5A
#define CFLAGS_MASK (REG_ICASE | REG_NEWLINE | REG_DOTALL | REG_NOSUB | \
  REG_UTF | REG_UNGREEDY | REG_UCP | REG_PEND | REG_NOSPEC)

typedef struct
  {
  const char *label;
  int (*comp)(regex_t *, const char *, int);
  int (*exec)(const regex_t *, const char *, size_t, regmatch_t *, int);
  size_t (*error)(int, const regex_t *, char *, size_t);
  void (*free)(regex_t *);
  } wrapper;

static wrapper cg = {"cg-pcre2", pcre2_regcomp, pcre2_regexec,
  pcre2_regerror, pcre2_regfree};
static wrapper up = {"upstream", NULL, NULL, NULL, NULL};

static const char *object_path(void *fn)
{
Dl_info info;
if (dladdr(fn, &info) == 0 || info.dli_fname == NULL) return "?";
return info.dli_fname;
}

static void write_seeds(const char *dir, const char *patterns);

int LLVMFuzzerInitialize(int *argc, char ***argv);
int LLVMFuzzerInitialize(int *argc, char ***argv)
{
void *h, *bound;
char version[256] = "";
(void)argc;
(void)argv;
/* p3_init's refusal first, then the wrapper checks, then p3_init itself,
which under CG_PCRE2_ABI_PREFLIGHT prints the library and exits. */
if (pcre2_config_8(PCRE2_CONFIG_VERSION, NULL) > (int)sizeof version ||
    pcre2_config_8(PCRE2_CONFIG_VERSION, version) < 0 ||
    strstr(version, "(cg)") == NULL)
  {
  fprintf(stderr, "cg-pcre2-abi: %s reports version \"%s\": not cg-pcre2, "
    "refusing to run (is LD_LIBRARY_PATH set to cg-pcre2's library?)\n",
    object_path((void *)pcre2_config_8), version);
  _exit(1);
  }
h = dlopen(POSIX_REF, RTLD_NOW | RTLD_LOCAL);
if (h == NULL)
  {
  fprintf(stderr, "cg-pcre2-abi: posix: %s\n", dlerror());
  _exit(1);
  }
*(void **)(&up.comp) = dlsym(h, "pcre2_regcomp");
*(void **)(&up.exec) = dlsym(h, "pcre2_regexec");
*(void **)(&up.error) = dlsym(h, "pcre2_regerror");
*(void **)(&up.free) = dlsym(h, "pcre2_regfree");
if (up.comp == NULL || up.exec == NULL || up.error == NULL || up.free == NULL)
  {
  fprintf(stderr, "cg-pcre2-abi: posix: %s lacks a pcre2_reg* function\n",
    POSIX_REF);
  _exit(1);
  }
/* Two wrappers, one engine: upstream's wrapper must be another object
than cg-pcre2's, and its pcre2_compile_8 the one this process links. */
if (strcmp(object_path((void *)up.comp), object_path((void *)cg.comp)) == 0)
  {
  fprintf(stderr, "cg-pcre2-abi: posix: both wrappers are %s\n",
    object_path((void *)cg.comp));
  _exit(1);
  }
bound = dlsym(h, "pcre2_compile_8");
if (bound != (void *)pcre2_compile_8)
  {
  fprintf(stderr, "cg-pcre2-abi: posix: upstream's wrapper binds "
    "pcre2_compile_8 in %s, not %s\n", object_path(bound),
    object_path((void *)pcre2_compile_8));
  _exit(1);
  }
if (getenv("CG_PCRE2_ABI_PREFLIGHT") != NULL)
  printf("cg-pcre2-abi: posix: cg-pcre2's wrapper %s, upstream's %s\n",
    object_path((void *)cg.comp), object_path((void *)up.comp));
p3_init();
if (getenv("CG_PCRE2_POSIX_SEEDS") != NULL)
  write_seeds(getenv("CG_PCRE2_POSIX_SEEDS"),
    getenv("CG_PCRE2_POSIX_PATTERNS"));
return 0;
}

/* ------------------------------------------------------------- seeds */

/* With CG_PCRE2_POSIX_SEEDS set to a directory, each line of the file
CG_PCRE2_POSIX_PATTERNS becomes an input there: CFLAGS, EFLAGS, NMATCH,
PATTERN and SUBJECT, tab-separated, the flags as REG_* names joined by
"|" (or "-"), and \n in SUBJECT a newline. Lines that are empty or
start with # are skipped. */
static int flag_bits(const char *names, int eflags)
{
static const struct { const char *name; int c, e; } table[] = {
  {"REG_EXTENDED", REG_EXTENDED, -1}, {"REG_ICASE", REG_ICASE, -1},
  {"REG_NEWLINE", REG_NEWLINE, -1}, {"REG_DOTALL", REG_DOTALL, -1},
  {"REG_NOSUB", REG_NOSUB, -1}, {"REG_UTF", REG_UTF, -1},
  {"REG_UNGREEDY", REG_UNGREEDY, -1}, {"REG_UCP", REG_UCP, -1},
  {"REG_PEND", REG_PEND, -1}, {"REG_NOSPEC", REG_NOSPEC, -1},
  {"REG_NOTBOL", -1, 1}, {"REG_NOTEOL", -1, 2}, {"REG_NOTEMPTY", -1, 4},
  {"REG_STARTEND", -1, 8}};
int bits = 0;
char buf[256], *tok, *save;
if (strcmp(names, "-") == 0) return 0;
snprintf(buf, sizeof buf, "%s", names);
for (tok = strtok_r(buf, "|", &save); tok; tok = strtok_r(NULL, "|", &save))
  {
  size_t i;
  for (i = 0; i < sizeof table / sizeof *table; i++)
    if (strcmp(tok, table[i].name) == 0)
      {
      int v = eflags ? table[i].e : table[i].c;
      if (v < 0) break;
      bits |= v;
      break;
      }
  if (i == sizeof table / sizeof *table || (eflags ? table[i].e : table[i].c) < 0)
    {
    fprintf(stderr, "cg-pcre2-abi: posix seeds: unknown flag %s\n", tok);
    _exit(1);
    }
  }
return bits;
}

static void write_seeds(const char *dir, const char *patterns)
{
FILE *in = patterns == NULL ? NULL : fopen(patterns, "r");
char line[4096];
int n = 0;
if (in == NULL)
  {
  fprintf(stderr, "cg-pcre2-abi: posix seeds: cannot read %s\n",
    patterns == NULL ? "CG_PCRE2_POSIX_PATTERNS (unset)" : patterns);
  _exit(1);
  }
while (fgets(line, sizeof line, in) != NULL)
  {
  char *f[5], *save, path[4096];
  unsigned char hdr[8];
  size_t len = strlen(line), plen;
  int k, cflags;
  FILE *out;
  if (len > 0 && line[len - 1] == '\n') line[--len] = 0;
  if (len == 0 || line[0] == '#') continue;
  f[0] = strtok_r(line, "\t", &save);
  for (k = 1; k < 5; k++) f[k] = strtok_r(NULL, "\t", &save);
  if (f[3] == NULL)
    {
    fprintf(stderr, "cg-pcre2-abi: posix seeds: short line %d\n", n + 1);
    _exit(1);
    }
  if (f[4] == NULL) f[4] = "";
  if (f[4][0] != 0)
    {
    char *w = f[4];
    for (const char *r = f[4]; *r != 0; r++)
      *w++ = (r[0] == '\\' && r[1] == 'n') ? (r++, '\n') : *r;
    *w = 0;
    }
  cflags = flag_bits(f[0], 0);
  plen = strlen(f[3]);
  hdr[0] = (unsigned char)cflags;
  hdr[1] = (unsigned char)(cflags >> 8);
  hdr[2] = (unsigned char)flag_bits(f[1], 1);
  hdr[3] = (unsigned char)atoi(f[2]);
  hdr[4] = hdr[5] = 0;
  hdr[6] = (unsigned char)plen;
  hdr[7] = (unsigned char)(plen >> 8);
  snprintf(path, sizeof path, "%s/posix-line-%d", dir, ++n);
  out = fopen(path, "wb");
  if (out == NULL || fwrite(hdr, 1, 8, out) != 8 ||
      fwrite(f[3], 1, plen, out) != plen ||
      fwrite(f[4], 1, strlen(f[4]), out) != strlen(f[4]) || fclose(out) != 0)
    { perror(path); _exit(1); }
  }
fclose(in);
printf("cg-pcre2-abi: posix: %d seeds from %s\n", n, patterns);
_exit(0);
}

/* --------------------------------------------------------- one side */

typedef struct
  {
  regex_t re;
  int comp_rc, exec_rc;
  regmatch_t *pm;  /* nmatch entries, then P3_PM_GUARD guard entries */
  } side;

static void check_pm_guard(const wrapper *w, const regmatch_t *pm,
  size_t nmatch)
{
for (size_t i = nmatch; i < nmatch + P3_PM_GUARD; i++)
  if (pm[i].rm_so != (regoff_t)P3_PM_FILL || pm[i].rm_eo != (regoff_t)P3_PM_FILL)
    p3_finding("%s regexec wrote past its %zu-entry regmatch_t array "
      "(entry %zu)", w->label, nmatch, i);
}

static void run_exec(const wrapper *w, side *s, const char *subject,
  size_t nmatch, int eflags, regoff_t so, regoff_t eo)
{
/* REG_STARTEND reads pmatch[0] even with nmatch 0. */
size_t entries = (nmatch == 0 ? 1 : nmatch) + P3_PM_GUARD;
s->pm = malloc(entries * sizeof *s->pm);
if (s->pm == NULL) abort();
for (size_t i = 0; i < entries; i++)
  s->pm[i].rm_so = s->pm[i].rm_eo = (regoff_t)P3_PM_FILL;
if (eflags & REG_STARTEND)
  {
  s->pm[0].rm_so = so;
  s->pm[0].rm_eo = eo;
  }
s->exec_rc = w->exec(&s->re, subject, nmatch,
  nmatch == 0 && !(eflags & REG_STARTEND) ? NULL : s->pm, eflags);
#ifdef CG_PCRE2_ABI_SELFTEST
if (w == &cg && P3_SELFTEST("posix-guard"))
  {
  P3_LOG("writing the first guard entry after the regmatch_t array\n");
  ((volatile regmatch_t *)s->pm)[nmatch].rm_so = 0;
  }
if (w == &cg && P3_SELFTEST("posix-diff") && nmatch > 0)
  {
  P3_LOG("changing cg-pcre2's pmatch[0].rm_eo\n");
  s->pm[0].rm_eo ^= 1;
  }
if (w == &cg && P3_SELFTEST("posix-startend") && nmatch == 0 &&
    (eflags & REG_STARTEND))
  {
  P3_LOG("changing cg-pcre2's pmatch[0].rm_eo under REG_STARTEND, nmatch 0\n");
  s->pm[0].rm_eo ^= 1;
  }
#endif
/* REG_STARTEND with nmatch 0 reads pmatch[0] and must leave it alone. */
check_pm_guard(w, s->pm, nmatch == 0 && (eflags & REG_STARTEND) ? 1 : nmatch);
}

/* regerror into a buffer of `size` bytes followed by guard bytes; the
text goes to `text` (at most `cap` bytes). */
static size_t run_error(const wrapper *w, int code, const regex_t *re,
  size_t size, char *text, size_t cap)
{
char *buf = malloc(size + P3_GUARD);
size_t need;
if (buf == NULL) abort();
memset(buf, P3_GUARD_BYTE, size + P3_GUARD);
need = w->error(code, re, buf, size);
#ifdef CG_PCRE2_ABI_SELFTEST
if (w == &cg && P3_SELFTEST("posix-regerror") && size > 0 && size < need)
  {
  P3_LOG("writing one byte past cg-pcre2's regerror buffer\n");
  ((volatile char *)buf)[size] = 0;
  }
/* posix-regerror-null-N: the same write, only with a NULL regex_t and
code N, so each NULL-form call has a fault only it can see. */
if (w == &cg && re == NULL && size > 0 && size < need &&
    strncmp(p3_selftest(), "posix-regerror-null-", 20) == 0 &&
    code == atoi(p3_selftest() + 20))
  {
  P3_LOG("writing one byte past cg-pcre2's regerror buffer (NULL regex_t)\n");
  ((volatile char *)buf)[size] = 0;
  }
#endif
for (size_t i = 0; i < P3_GUARD; i++)
  if ((unsigned char)buf[size + i] != P3_GUARD_BYTE)
    p3_finding("%s regerror(%d) wrote past its %zu-byte buffer (guard byte "
      "%zu)", w->label, code, size, i);
if (size > 0 && memchr(buf, 0, size) == NULL)
  p3_finding("%s regerror(%d) left its %zu-byte buffer unterminated",
    w->label, code, size);
memset(text, 0, cap);
if (size > 0) memcpy(text, buf, size < cap ? size : cap);
free(buf);
return need;
}

/* regerror on both wrappers for one code, at three buffer sizes. */
static void compare_error(int code, const regex_t *cre, const regex_t *ure)
{
char ct[512], ut[512];
size_t cn = run_error(&cg, code, cre, 0, ct, sizeof ct);
size_t un = run_error(&up, code, ure, 0, ut, sizeof ut);
if (cn != un)
  p3_finding("regerror(%d) needs %zu bytes in cg-pcre2's wrapper, %zu in "
    "upstream's", code, cn, un);
if (cn == 0 || cn > sizeof ct) return;
for (int k = 0; k < 2; k++)
  {
  size_t size = k == 0 ? cn / 2 : cn;
  size_t a = run_error(&cg, code, cre, size, ct, sizeof ct);
  size_t b = run_error(&up, code, ure, size, ut, sizeof ut);
  if (a != b || memcmp(ct, ut, sizeof ct) != 0)
    p3_finding("regerror(%d) into %zu bytes: cg-pcre2 \"%s\" (%zu), "
      "upstream \"%s\" (%zu)", code, size, ct, a, ut, b);
  }
}

/* ------------------------------------------------------------- input */

int LLVMFuzzerTestOneInput(const uint8_t *data, size_t size);
int LLVMFuzzerTestOneInput(const uint8_t *data, size_t size)
{
side c, u;
char *pattern, *subject;
size_t plen, slen, nmatch, rest;
int cflags, eflags;
regoff_t so = 0, eo = 0;
if (P3_SELFTEST("crash")) p3_finding("selftest: a planted POSIX crash");
if (size < 8) return 0;
cflags = (data[0] | data[1] << 8) & CFLAGS_MASK;
eflags = ((data[2] & 1) ? REG_NOTBOL : 0) | ((data[2] & 2) ? REG_NOTEOL : 0) |
  ((data[2] & 4) ? REG_NOTEMPTY : 0) | ((data[2] & 8) ? REG_STARTEND : 0);
nmatch = data[3];
rest = size - 8;
plen = (size_t)data[6] | (size_t)data[7] << 8;
if (plen > rest) plen = rest;
slen = rest - plen;

/* Both strings NUL-terminated, as regcomp and regexec read them. */
pattern = malloc(plen + 1);
if (pattern == NULL) abort();
memcpy(pattern, data + 8, plen);
pattern[plen] = 0;
if (slen == 0)
  {
  slen = plen;
  subject = malloc(slen + 1);
  if (subject == NULL) abort();
  memcpy(subject, data + 8, slen);
  }
else
  {
  subject = malloc(slen + 1);
  if (subject == NULL) abort();
  memcpy(subject, data + 8 + plen, slen);
  }
subject[slen] = 0;
if (eflags & REG_STARTEND)
  {
  size_t cut = data[5] > slen ? slen : data[5];
  so = (regoff_t)(data[4] > slen - cut ? slen - cut : data[4]);
  eo = (regoff_t)(slen - cut);
  }

memset(&c, 0, sizeof c);
memset(&u, 0, sizeof u);
if (cflags & REG_PEND)
  {
  c.re.re_endp = pattern + plen;
  u.re.re_endp = pattern + plen;
  }
c.comp_rc = cg.comp(&c.re, pattern, cflags);
u.comp_rc = up.comp(&u.re, pattern, cflags);
if (c.comp_rc != u.comp_rc)
  p3_finding("regcomp(cflags 0x%x) returns %d in cg-pcre2's wrapper, %d in "
    "upstream's", cflags, c.comp_rc, u.comp_rc);
if (c.comp_rc == 0 && c.re.re_nsub != u.re.re_nsub)
  p3_finding("regcomp: re_nsub %zu in cg-pcre2's wrapper, %zu in upstream's",
    c.re.re_nsub, u.re.re_nsub);
if (c.comp_rc != 0 && c.re.re_erroffset != u.re.re_erroffset)
  p3_finding("regcomp: re_erroffset %zu in cg-pcre2's wrapper, %zu in "
    "upstream's", c.re.re_erroffset, u.re.re_erroffset);
if (c.comp_rc == 0)
  {
  run_exec(&cg, &c, subject, nmatch, eflags, so, eo);
  run_exec(&up, &u, subject, nmatch, eflags, so, eo);
  if (c.exec_rc != u.exec_rc)
    p3_finding("regexec(nmatch %zu, eflags 0x%x) returns %d in cg-pcre2's "
      "wrapper, %d in upstream's", nmatch, eflags, c.exec_rc, u.exec_rc);
  /* With REG_STARTEND and nmatch 0, entry 0 too: both wrappers must
  leave it as it was given. */
  for (size_t i = 0; i < (nmatch == 0 && (eflags & REG_STARTEND) ? 1 : nmatch); i++)
    if (c.pm[i].rm_so != u.pm[i].rm_so || c.pm[i].rm_eo != u.pm[i].rm_eo)
      p3_finding("regexec: pmatch[%zu] is (%d, %d) in cg-pcre2's wrapper, "
        "(%d, %d) in upstream's", i, c.pm[i].rm_so, c.pm[i].rm_eo,
        u.pm[i].rm_so, u.pm[i].rm_eo);
  compare_error(c.exec_rc, &c.re, &u.re);
  compare_error(c.exec_rc, NULL, NULL);
  }
/* Each code with the regex_t regcomp filled in (compiled, or holding
the error offset) and with NULL. */
compare_error(c.comp_rc, &c.re, &u.re);
compare_error(c.comp_rc, NULL, NULL);
for (int k = 0; k < 2; k++)
  {
  int code = (data[2] >> 4) + 16 * k - 1;
  compare_error(code, &c.re, &u.re);
  compare_error(code, NULL, NULL);
  }
if (c.comp_rc == 0)
  {
  cg.free(&c.re);
  up.free(&u.re);
  }
free(c.pm);
free(u.pm);
free(pattern);
free(subject);
return 0;
}
