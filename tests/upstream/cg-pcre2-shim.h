/* cg-pcre2-shim.h: the public-API helpers that cg-pcre2's patched pcre2test uses
in place of libpcre2's internal structures (tests/upstream/README.md).

Upstream pcre2test reads and writes fields of pcre2_real_code,
pcre2_real_match_data and the context structures directly. cg-pcre2's objects
are opaque and laid out differently (design 3.3), so the patch
(patches/0001-public-api-only.patch) routes every such access through the
helpers here:

  - Shadow contexts. pcre2test's modifier table writes compile and match
    context fields by offset, ORs option bits into them and copies whole
    contexts with memcpy(). Those writes now go to the p3_*_context shadows
    below, which have the fields pcre2test names. p3_cc_apply() and
    p3_mc_apply() copy a shadow into a real library context through the
    pcre2_set_* functions just before each call that takes a context.
  - Code facts. The pattern flags that pcre2_pattern_info() does not report
    (newline or \R convention forced by the pattern, the optimization flags)
    are recomputed from public information and kept in a small table keyed
    by the code pointer. The caseless first and last code unit flags come
    from cg_pcre2_pattern_flags().
  - Match facts. The consulted-text bounds come from cg_pcre2_get_leftchar()
    and cg_pcre2_get_rightchar().
  - Small wrappers for the options and JIT state of a compiled pattern.

pcre2test.c includes this file once. The part that does not depend on the
code unit width comes first; the file then includes itself once per width
that config.h turns on (8 always; 16 and 32 for the wide conformance runs,
CG_PCRE2_PCRE2TEST_WIDE), with P3W set to the width, to define that width's
helpers with a _8, _16 or _32 suffix. The patched pcre2test_inc.h maps the
plain names (p3_cc_apply, p3_match_context, ...) to its width's, the way it
maps its own globals with PCRE2_SUFFIX. */

#ifndef P3W

/* -------------------- Width-independent part (once) -------------------- */

/* The compile context shadow has no width-specific field, so one type
serves every width. */

typedef struct p3_compile_context {
  int (*stack_guard)(uint32_t, void *);
  void *stack_guard_data;
  const uint8_t *tables;
  PCRE2_SIZE max_pattern_length;
  PCRE2_SIZE max_pattern_compiled_length;
  uint16_t bsr_convention;
  uint16_t newline_convention;
  uint32_t parens_nest_limit;
  uint32_t extra_options;
  uint32_t max_varlookbehind;
  uint32_t optimization_flags;
} p3_compile_context;

/* The library's own defaults, from pcre2_config() where it reports them
(newline, \R, parenthesis nesting and the three match limits), so that an
applied shadow that nobody modified behaves like a default context. Every
build has the 8-bit library, and cg-pcre2's three libraries report the same
values. */

static uint32_t
p3_config_u32(uint32_t what, uint32_t fallback)
{
uint32_t value;
if (pcre2_config_8(what, &value) < 0) return fallback;
return value;
}

static p3_compile_context *
p3_cc_new(void)
{
p3_compile_context *c = calloc(1, sizeof(*c));
if (c == NULL) return NULL;
c->max_pattern_length = PCRE2_UNSET;
c->max_pattern_compiled_length = PCRE2_UNSET;
c->bsr_convention = (uint16_t)p3_config_u32(PCRE2_CONFIG_BSR, PCRE2_BSR_UNICODE);
c->newline_convention = (uint16_t)p3_config_u32(PCRE2_CONFIG_NEWLINE,
  NEWLINE_DEFAULT);
c->parens_nest_limit = p3_config_u32(PCRE2_CONFIG_PARENSLIMIT, PARENS_NEST_LIMIT);
c->max_varlookbehind = MAX_VARLOOKBEHIND;
c->optimization_flags = PCRE2_OPTIMIZATION_ALL;
return c;
}

/* pcre2_set_optimize() semantics on the shadow (pcre2_context.c). pcre2test
ignores the return value. */

static void
p3_cc_set_optimize(void *ctx, uint32_t directive)
{
p3_compile_context *c = ctx;
if (directive == PCRE2_OPTIMIZATION_NONE) c->optimization_flags = 0;
else if (directive == PCRE2_OPTIMIZATION_FULL)
  c->optimization_flags = PCRE2_OPTIMIZATION_ALL;
else if (directive >= PCRE2_AUTO_POSSESS && directive <= PCRE2_START_OPTIMIZE_OFF)
  {
  uint32_t bit = 1u << ((directive >> 1) - 32);
  if ((directive & 1) != 0) c->optimization_flags &= ~bit;
    else c->optimization_flags |= bit;
  }
}

static void
p3_cc_set_newline(void *ctx, uint32_t newline)
{
((p3_compile_context *)ctx)->newline_convention = (uint16_t)newline;
}

/* ------------------------------- Code facts ------------------------------- */

/* flags holds PCRE2_NL_SET and PCRE2_BSR_SET (pcre2_internal.h), optim the
PCRE2_OPTIM_* bits. Every path that creates a code object (compile, copy,
deserialize) records its facts; a pointer without an entry gets the facts
that its options imply. The table is keyed by the code pointer, whatever its
width, grows as needed and is freed at exit. */

typedef struct p3_code_facts {
  const void *code;
  uint32_t flags;
  uint32_t optim;
} p3_code_facts;

static p3_code_facts *p3_facts = NULL;
static size_t p3_facts_used = 0;
static size_t p3_facts_size = 0;

static uint32_t
p3_optim_from_options(uint32_t optim, uint32_t options)
{
if ((options & PCRE2_NO_AUTO_POSSESS) != 0) optim &= ~PCRE2_OPTIM_AUTO_POSSESS;
if ((options & PCRE2_NO_DOTSTAR_ANCHOR) != 0)
  optim &= ~PCRE2_OPTIM_DOTSTAR_ANCHOR;
if ((options & PCRE2_NO_START_OPTIMIZE) != 0)
  optim &= ~PCRE2_OPTIM_START_OPTIMIZE;
return optim;
}

static p3_code_facts *
p3_facts_find(const void *code)
{
size_t i;
for (i = 0; i < p3_facts_used; i++)
  if (p3_facts[i].code == code) return p3_facts + i;
return NULL;
}

static void
p3_facts_put(const void *code, uint32_t flags, uint32_t optim)
{
p3_code_facts *f;
if (code == NULL) return;
f = p3_facts_find(code);
if (f == NULL)
  {
  if (p3_facts_used == p3_facts_size)
    {
    size_t newsize = (p3_facts_size == 0)? 32 : p3_facts_size * 2;
    p3_code_facts *n = realloc(p3_facts, newsize * sizeof(*n));
    if (n == NULL) return;
    p3_facts = n;
    p3_facts_size = newsize;
    }
  f = p3_facts + p3_facts_used++;
  f->code = code;
  }
f->flags = flags;
f->optim = optim;
}

static void
p3_facts_free(void)
{
free(p3_facts);
p3_facts = NULL;
p3_facts_used = p3_facts_size = 0;
}

/* The start-of-pattern items (pso_list in pcre2_compile.c) that
p3_pattern_start_flags() skips or records, except the width's own (*UTF8),
(*UTF16) or (*UTF32) (STRING_UTFn_RIGHTPAR), which P3_UTFN adds. */

static const char *const p3_start_items[] = {
  "UTF)", "UCP)", "NOTEMPTY)", "NOTEMPTY_ATSTART)",
  "NO_AUTO_POSSESS)", "NO_DOTSTAR_ANCHOR)", "NO_JIT)", "NO_START_OPT)",
  "CASELESS_RESTRICT)", "TURKISH_CASING)", "LIMIT_HEAP=", "LIMIT_MATCH=",
  "LIMIT_DEPTH=", "LIMIT_RECURSION=", "CR)", "LF)", "CRLF)", "ANY)", "NUL)",
  "ANYCRLF)", "BSR_ANYCRLF)", "BSR_UNICODE)" };

/* The flag a start-of-pattern item sets, if any. */

static uint32_t
p3_start_item_flag(const char *item)
{
if (strncmp(item, "BSR_", 4) == 0) return PCRE2_BSR_SET;
if (strcmp(item, "CR)") == 0 || strcmp(item, "LF)") == 0 ||
    strcmp(item, "CRLF)") == 0 || strcmp(item, "ANY)") == 0 ||
    strcmp(item, "NUL)") == 0 || strcmp(item, "ANYCRLF)") == 0)
  return PCRE2_NL_SET;
return 0;
}

/* ------------------------ One part per code width ------------------------ */

#define P3_GLUE2(a, b) a##b
#define P3_GLUE(a, b) P3_GLUE2(a, b)
#define P3_W(name) P3_GLUE(name, P3W)

#ifdef SUPPORT_PCRE2_8
#define P3W 8
#include "cg-pcre2-shim.h"
#undef P3W
#endif

#ifdef SUPPORT_PCRE2_16
#define P3W 16
#include "cg-pcre2-shim.h"
#undef P3W
#endif

#ifdef SUPPORT_PCRE2_32
#define P3W 32
#include "cg-pcre2-shim.h"
#undef P3W
#endif

#else  /* P3W: the helpers for one code unit width */

/* PCRE2_UCHAR and PCRE2_SPTR are macros of pcre2.h and pcre2test.c, so the
width's types are named here rather than pasted. */

#if P3W == 8
#define P3_UCHAR PCRE2_UCHAR8
#define P3_SPTR PCRE2_SPTR8
#define P3_UTFN "UTF8)"
#elif P3W == 16
#define P3_UCHAR PCRE2_UCHAR16
#define P3_SPTR PCRE2_SPTR16
#define P3_UTFN "UTF16)"
#else
#define P3_UCHAR PCRE2_UCHAR32
#define P3_SPTR PCRE2_SPTR32
#define P3_UTFN "UTF32)"
#endif

/* The match context shadow, per width because its callbacks take the
width's types. The three have the same layout (all pointers and integers in
the same order), as libpcre2's own contexts do, so pcre2test's modifier
table, which uses one width's offsets for all (PCRE2_REAL_MATCH_CONTEXT),
stays right. */

typedef struct P3_W(p3_match_context_) {
  P3_W(pcre2_jit_callback_) jit_cb;  /* upstream: jit_callback */
  void *jit_cb_data;                 /* upstream: jit_callback_data */
  int (*callout)(P3_W(pcre2_callout_block_) *, void *);
  void *callout_data;
  int (*substitute_callout)(P3_W(pcre2_substitute_callout_block_) *, void *);
  void *substitute_callout_data;
  PCRE2_SIZE (*substitute_case_callout)(P3_SPTR, PCRE2_SIZE,
    P3_UCHAR *, PCRE2_SIZE, int, void *);
  void *substitute_case_callout_data;
  PCRE2_SIZE offset_limit;
  uint32_t heap_limit;
  uint32_t match_limit;
  uint32_t depth_limit;
} P3_W(p3_match_context_);

static P3_W(p3_match_context_) *
P3_W(p3_mc_new_)(void)
{
P3_W(p3_match_context_) *c = calloc(1, sizeof(*c));
if (c == NULL) return NULL;
c->offset_limit = PCRE2_UNSET;
c->heap_limit = p3_config_u32(PCRE2_CONFIG_HEAPLIMIT, HEAP_LIMIT);
c->match_limit = p3_config_u32(PCRE2_CONFIG_MATCHLIMIT, MATCH_LIMIT);
c->depth_limit = p3_config_u32(PCRE2_CONFIG_DEPTHLIMIT, MATCH_LIMIT_DEPTH);
return c;
}

/* Copy a shadow into a library context. A NULL library context (a stub that
could not create one) gives NULL, which the library treats as "defaults". */

static P3_W(pcre2_compile_context_) *
P3_W(p3_cc_apply_)(P3_W(pcre2_compile_context_) *lib, const p3_compile_context *c)
{
if (lib == NULL || c == NULL) return NULL;
(void)P3_W(pcre2_set_bsr_)(lib, c->bsr_convention);
(void)P3_W(pcre2_set_newline_)(lib, c->newline_convention);
(void)P3_W(pcre2_set_parens_nest_limit_)(lib, c->parens_nest_limit);
(void)P3_W(pcre2_set_max_pattern_length_)(lib, c->max_pattern_length);
(void)P3_W(pcre2_set_max_pattern_compiled_length_)(lib,
  c->max_pattern_compiled_length);
/* CG_PCRE2_NO_LINEAR in the environment keeps every pattern on the
backtracking matcher (CG_PCRE2_EXTRA_NO_LINEAR, ABI-013): ci/conformance.sh sets
it for testinput15, whose limit tests expect libpcre2's limit errors, as
RunTest keeps that file off JIT. */
(void)P3_W(pcre2_set_compile_extra_options_)(lib, c->extra_options |
  (getenv("CG_PCRE2_NO_LINEAR") != NULL ? CG_PCRE2_EXTRA_NO_LINEAR : 0));
(void)P3_W(pcre2_set_max_varlookbehind_)(lib, c->max_varlookbehind);
(void)P3_W(pcre2_set_character_tables_)(lib, c->tables);
(void)P3_W(pcre2_set_compile_recursion_guard_)(lib, c->stack_guard,
  c->stack_guard_data);
if (c->optimization_flags == PCRE2_OPTIMIZATION_ALL)
  (void)P3_W(pcre2_set_optimize_)(lib, PCRE2_OPTIMIZATION_FULL);
else
  {
  (void)P3_W(pcre2_set_optimize_)(lib, PCRE2_OPTIMIZATION_NONE);
  if ((c->optimization_flags & PCRE2_OPTIM_AUTO_POSSESS) != 0)
    (void)P3_W(pcre2_set_optimize_)(lib, PCRE2_AUTO_POSSESS);
  if ((c->optimization_flags & PCRE2_OPTIM_DOTSTAR_ANCHOR) != 0)
    (void)P3_W(pcre2_set_optimize_)(lib, PCRE2_DOTSTAR_ANCHOR);
  if ((c->optimization_flags & PCRE2_OPTIM_START_OPTIMIZE) != 0)
    (void)P3_W(pcre2_set_optimize_)(lib, PCRE2_START_OPTIMIZE);
  }
return lib;
}

static P3_W(pcre2_match_context_) *
P3_W(p3_mc_apply_)(P3_W(pcre2_match_context_) *lib,
  const P3_W(p3_match_context_) *c)
{
if (lib == NULL || c == NULL) return NULL;
P3_W(pcre2_jit_stack_assign_)(lib, c->jit_cb, c->jit_cb_data);
(void)P3_W(pcre2_set_callout_)(lib, c->callout, c->callout_data);
(void)P3_W(pcre2_set_substitute_callout_)(lib, c->substitute_callout,
  c->substitute_callout_data);
(void)P3_W(pcre2_set_substitute_case_callout_)(lib, c->substitute_case_callout,
  c->substitute_case_callout_data);
(void)P3_W(pcre2_set_offset_limit_)(lib, c->offset_limit);
(void)P3_W(pcre2_set_heap_limit_)(lib, c->heap_limit);
(void)P3_W(pcre2_set_match_limit_)(lib, c->match_limit);
(void)P3_W(pcre2_set_depth_limit_)(lib, c->depth_limit);
return lib;
}

/* ------------------------------ Code helpers ------------------------------ */

static uint32_t
P3_W(p3_code_options_)(const P3_W(pcre2_code_) *code)
{
uint32_t options = 0;
if (code == NULL || P3_W(pcre2_pattern_info_)(code, PCRE2_INFO_ALLOPTIONS,
    &options) < 0)
  return 0;
return options;
}

static BOOL
P3_W(p3_code_utf_)(const P3_W(pcre2_code_) *code)
{
return (P3_W(p3_code_options_)(code) & PCRE2_UTF) != 0;
}

/* The POSIX sanity check's capture count (the POSIX wrapper is 8-bit
only). */

#if P3W == 8
static uint32_t
P3_W(p3_code_capture_count_)(const P3_W(pcre2_code_) *code)
{
uint32_t count = 0;
if (code == NULL) return 0;
(void)P3_W(pcre2_pattern_info_)(code, PCRE2_INFO_CAPTURECOUNT, &count);
return count;
}
#endif

/* Upstream tests executable_jit != NULL; the public equivalent is a
non-zero PCRE2_INFO_JITSIZE. */

static BOOL
P3_W(p3_code_jit_compiled_)(const P3_W(pcre2_code_) *code)
{
size_t size = 0;
if (code == NULL ||
    P3_W(pcre2_pattern_info_)(code, PCRE2_INFO_JITSIZE, &size) < 0)
  return FALSE;
return size != 0;
}

/* The leftmost and rightmost characters a match consulted (allusedtext, and
the "<" markers of a partial match): private to libpcre2's match data, read
here through cg-pcre2's own accessors (cg-pcre2 additions in pcre2.h). The
fallbacks (the match bounds) are kept for the callers' signatures. */

static PCRE2_SIZE
P3_W(p3_match_leftchar_)(const P3_W(pcre2_match_data_) *md, PCRE2_SIZE fallback)
{
(void)fallback;
return P3_W(cg_pcre2_get_leftchar_)((P3_W(pcre2_match_data_) *)md);
}

static PCRE2_SIZE
P3_W(p3_match_rightchar_)(const P3_W(pcre2_match_data_) *md, PCRE2_SIZE fallback)
{
(void)fallback;
return P3_W(cg_pcre2_get_rightchar_)((P3_W(pcre2_match_data_) *)md);
}

/* --------------------------- Code facts (width) --------------------------- */

static void
P3_W(p3_facts_set_)(const P3_W(pcre2_code_) *code, uint32_t flags, uint32_t optim)
{
p3_facts_put(code, flags, optim);
}

static void
P3_W(p3_facts_reset_)(const P3_W(pcre2_code_) *code)
{
p3_facts_put(code, 0, p3_optim_from_options(PCRE2_OPTIMIZATION_ALL,
  P3_W(p3_code_options_)(code)));
}

static void
P3_W(p3_facts_copy_)(const P3_W(pcre2_code_) *to, const P3_W(pcre2_code_) *from)
{
p3_code_facts *f = p3_facts_find(from);
if (f == NULL) P3_W(p3_facts_reset_)(to);
  else p3_facts_put(to, f->flags, f->optim);
}

/* The private flags /I prints: the recorded newline and \R facts, plus
PCRE2_FIRSTCASELESS and PCRE2_LASTCASELESS from cg_pcre2_pattern_flags(). */

static uint32_t
P3_W(p3_code_flags_)(const P3_W(pcre2_code_) *code)
{
p3_code_facts *f = p3_facts_find(code);
uint32_t flags = (f == NULL)? 0 : f->flags;
uint32_t p3flags = 0;
if (code != NULL && P3_W(cg_pcre2_pattern_flags_)(code, &p3flags) == 0)
  {
  if ((p3flags & CG_PCRE2_FIRSTCASELESS) != 0) flags |= PCRE2_FIRSTCASELESS;
  if ((p3flags & CG_PCRE2_LASTCASELESS) != 0) flags |= PCRE2_LASTCASELESS;
  }
return flags;
}

static uint32_t
P3_W(p3_code_optim_)(const P3_W(pcre2_code_) *code)
{
p3_code_facts *f = p3_facts_find(code);
if (f == NULL)
  return p3_optim_from_options(PCRE2_OPTIMIZATION_ALL,
    P3_W(p3_code_options_)(code));
return f->optim;
}

/* The newline and \R flags that the start-of-pattern items set
(pso_list in pcre2_compile.c). Scanning stops at the first item that is not
one of them, as the compiler does. The pattern is in the width's code
units; the items are ASCII. */

static BOOL
P3_W(p3_units_match_)(P3_SPTR p, const char *s, size_t n)
{
size_t i;
for (i = 0; i < n; i++)
  if (p[i] != (unsigned char)s[i]) return FALSE;
return TRUE;
}

static uint32_t
P3_W(p3_pattern_start_flags_)(P3_SPTR pattern, PCRE2_SIZE length,
  uint32_t options)
{
const size_t nitems = sizeof(p3_start_items)/sizeof(p3_start_items[0]);
uint32_t flags = 0;
PCRE2_SIZE pos = 0;

if (pattern == NULL || (options & PCRE2_LITERAL) != 0) return 0;
if (length == PCRE2_ZERO_TERMINATED)
  for (length = 0; pattern[length] != 0; length++) {}

while (length - pos >= 2 && pattern[pos] == '(' && pattern[pos+1] == '*')
  {
  size_t i, n = 0;
  const char *item = NULL;
  for (i = 0; i <= nitems; i++)
    {
    const char *cand = (i == 0)? P3_UTFN : p3_start_items[i - 1];
    n = strlen(cand);
    if (length - pos - 2 >= n &&
        P3_W(p3_units_match_)(pattern + pos + 2, cand, n))
      {
      item = cand;
      break;
      }
    }
  if (item == NULL) break;
  pos += 2 + n;
  if (item[n - 1] == '=')
    {
    while (pos < length && pattern[pos] >= '0' && pattern[pos] <= '9') pos++;
    if (pos >= length || pattern[pos] != ')') break;
    pos++;
    }
  else flags |= p3_start_item_flag(item);
  }

return flags;
}

#undef P3_UCHAR
#undef P3_SPTR
#undef P3_UTFN

#endif  /* P3W */

/* End of cg-pcre2-shim.h */
