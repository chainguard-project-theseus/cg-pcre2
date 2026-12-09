/* tests/abi/callout.c: callouts through include/pcre2.h (ci/abi.sh).

The callout block layouts against the header, the callout traces of
numbered, string and automatic callouts (formatted as pcre2test does and
compared with snippets of PCRE2 10.49's testoutput2), the return-value
protocol, a callout that scribbles over its block and ovector, and
pcre2_callout_enumerate. Every check prints a line; the exit status is the
number of failures. */

#define PCRE2_CODE_UNIT_WIDTH 8
#include <pcre2.h>

#include <stdarg.h>
#include <stddef.h>
#include <stdint.h>
#include <stdio.h>
#include <string.h>

#include "check.h"

/* ---- the trace, formatted as pcre2test's callout_function ---- */

static char trace[8192];
static size_t trace_len;

static void out(const char *fmt, ...) {
  va_list ap;
  va_start(ap, fmt);
  int n = vsnprintf(trace + trace_len, sizeof trace - trace_len, fmt, ap);
  va_end(ap);
  if (n > 0) trace_len += (size_t)n;
  if (trace_len >= sizeof trace) trace_len = sizeof trace - 1;
}

static void spaces(size_t n) {
  while (n-- > 0) out(" ");
}

/* pcre2test's string callout delimiters. */
static uint32_t end_delimiter(uint32_t d) {
  static const char start[] = "`'\"^%#${";
  static const char end[] = "`'\"^%#$}";
  const char *p = strchr(start, (int)d);
  return (p != NULL && d != 0) ? (uint32_t)end[p - start] : d;
}

struct run {
  const char *pattern;
  int capture;          /* callout_capture */
  int first;            /* no callout yet in this match */
  PCRE2_SPTR last_mark; /* the mark of the previous callout */
  uint32_t fail_number; /* callout_fail: return fail_rc at this number */
  int fail_rc;
  int scribble;         /* overwrite the ovector and the block */
  int dfa;              /* pcre2_dfa_match */
  int calls;
  int bad_block;        /* fields that broke an invariant */
};

static int callout_fn(pcre2_callout_block *cb, void *data) {
  struct run *r = data;
  r->calls++;
  if (cb->version != 2 || cb->capture_top < 1 || cb->offset_vector[0] != PCRE2_UNSET ||
      cb->offset_vector[1] != PCRE2_UNSET || cb->start_match > cb->subject_length ||
      cb->current_position > cb->subject_length ||
      (cb->callout_string != NULL && cb->callout_string[cb->callout_string_length] != 0) ||
      (cb->callout_string == NULL && cb->callout_string_length != 0))
    r->bad_block++;

  int show_subject = r->first || r->capture || cb->callout_string != NULL;
  if (cb->callout_string != NULL) {
    uint32_t d = cb->callout_string[-1];
    out("Callout (%zu): %c%.*s%c", (size_t)cb->callout_string_offset, (int)d,
        (int)cb->callout_string_length, (const char *)cb->callout_string,
        (int)end_delimiter(d));
    if (!r->capture) out("\n");
  }
  if (r->capture) {
    if (cb->callout_string == NULL) out("Callout %u:", cb->callout_number);
    out(" last capture = %u\n", cb->capture_last);
    for (uint32_t i = 2; i < cb->capture_top * 2; i += 2) {
      out("%2u: ", i / 2);
      if (cb->offset_vector[i] == PCRE2_UNSET)
        out("<unset>");
      else
        out("%.*s", (int)(cb->offset_vector[i + 1] - cb->offset_vector[i]),
            (const char *)cb->subject + cb->offset_vector[i]);
      out("\n");
    }
  }
  if (show_subject) out("--->%.*s\n", (int)cb->subject_length, (const char *)cb->subject);
  if (cb->callout_number == 255) {
    out("%+3d ", (int)cb->pattern_position);
    if (cb->pattern_position > 99) out("\n    ");
  } else if (r->capture || cb->callout_string != NULL) {
    out("    ");
  } else {
    out("%3u ", cb->callout_number);
  }
  size_t pre = cb->start_match;
  size_t cur = cb->current_position >= cb->start_match ? cb->current_position : cb->start_match;
  size_t post = cur - cb->start_match;
  spaces(pre);
  out("^");
  if (post > 0) {
    spaces(post - 1);
    out("^");
  }
  spaces(cb->subject_length - pre - post + 4);
  if (cb->next_item_length != 0)
    out("%.*s", (int)cb->next_item_length, r->pattern + cb->pattern_position);
  else
    out("End of pattern");
  out("\n");
  if (cb->mark != r->last_mark) {
    if (cb->mark == NULL)
      out("Latest Mark: <unset>\n");
    else
      out("Latest Mark: %.*s\n", (int)cb->mark[-1], (const char *)cb->mark);
  }
  r->first = 0;
  r->last_mark = cb->mark;

  if (r->scribble) {
    for (uint32_t i = 0; i < cb->capture_top * 2; i++) cb->offset_vector[i] = 0;
    cb->capture_top = 0;
    cb->capture_last = 99;
    cb->mark = NULL;
    cb->subject_length = 0;
    cb->callout_flags = 0xff;
  }
  if (r->fail_number != 0 && cb->callout_number == r->fail_number) return r->fail_rc;
  return 0;
}

/* Matches `subject` and appends what pcre2test prints after the trace:
   the captures, or "No match", or the error. Returns pcre2_match's code. */
static int match(struct run *r, uint32_t options, const char *subject) {
  int errcode;
  PCRE2_SIZE erroff;
  pcre2_code *code =
      pcre2_compile((PCRE2_SPTR)r->pattern, PCRE2_ZERO_TERMINATED, options, &errcode, &erroff, NULL);
  if (code == NULL) {
    printf("FAIL compile %s: %d at %zu\n", r->pattern, errcode, (size_t)erroff);
    failures++;
    return -9999;
  }
  pcre2_match_data *md = pcre2_match_data_create_from_pattern(code, NULL);
  pcre2_match_context *mc = pcre2_match_context_create(NULL);
  pcre2_set_callout(mc, callout_fn, r);
  r->first = 1;
  r->last_mark = NULL;
  int ws[1000];
  int rc = r->dfa ? pcre2_dfa_match(code, (PCRE2_SPTR)subject, strlen(subject), 0, 0, md, mc, ws,
                                    sizeof ws / sizeof ws[0])
                  : pcre2_match(code, (PCRE2_SPTR)subject, strlen(subject), 0, 0, md, mc);
  if (rc > 0) {
    PCRE2_SIZE *ov = pcre2_get_ovector_pointer(md);
    for (int i = 0; i < rc; i++) {
      out("%2d: ", i);
      if (ov[2 * i] == PCRE2_UNSET)
        out("<unset>");
      else
        out("%.*s", (int)(ov[2 * i + 1] - ov[2 * i]), subject + ov[2 * i]);
      out("\n");
    }
  } else if (rc == PCRE2_ERROR_NOMATCH) {
    out("No match\n");
  } else {
    out("Failed: error %d\n", rc);
  }
  pcre2_match_context_free(mc);
  pcre2_match_data_free(md);
  pcre2_code_free(code);
  return rc;
}

/* Runs one testoutput2 snippet and compares the whole trace. */
static void snippet(const char *name, struct run r, uint32_t options, const char *subject,
                    const char *want) {
  trace_len = 0;
  trace[0] = 0;
  match(&r, options, subject);
  int same = strcmp(trace, want) == 0;
  printf("%s trace %s\n", same ? "ok  " : "FAIL", name);
  if (!same) {
    failures++;
    printf("--- want\n%s--- got\n%s---\n", want, trace);
  }
  CHECK(r.bad_block == 0);
}

/* ---- pcre2_callout_enumerate, formatted as pcre2test's callout_info ---- */

static const char *enum_pattern;

static int enumerate_fn(pcre2_callout_enumerate_block *cb, void *data) {
  int *stop_after = data;
  if (cb->version != 0) failures++;
  out("Callout ");
  if (cb->callout_string != NULL) {
    uint32_t d = cb->callout_string[-1];
    out("%c%.*s%c  ", (int)d, (int)cb->callout_string_length, (const char *)cb->callout_string,
        (int)end_delimiter(d));
  } else {
    out("%u  ", cb->callout_number);
  }
  size_t len = cb->next_item_length;
  if (len == 0 && enum_pattern[cb->pattern_position] != 0) len = 1;
  out("%.*s\n", (int)len, enum_pattern + cb->pattern_position);
  if (stop_after != NULL && --*stop_after == 0) return 42;
  return 0;
}

static int never_refuse(uint32_t depth, void *data) {
  (void)depth;
  (void)data;
  return 0;
}

/* Keeps the last callout's pattern_position and next_item_length. */
static int last_item_fn(pcre2_callout_enumerate_block *cb, void *data) {
  size_t *last = data;
  last[0] = cb->pattern_position;
  last[1] = cb->next_item_length;
  return 0;
}

static int counting_fn(pcre2_callout_enumerate_block *cb, void *data) {
  (void)cb;
  ++*(int *)data;
  return 0;
}

/* ---- the JIT path's callouts (ABI-008) ---- */

/* Keeps each callout's flags and start_match; returns `fail_rc` at call
   `fail_at`. */
struct jit_log {
  int calls;
  int fail_at;
  int fail_rc;
  uint32_t flags[8];
  size_t start[8];
};

static int jit_log_fn(pcre2_callout_block *cb, void *data) {
  struct jit_log *l = data;
  if (l->calls < 8) {
    l->flags[l->calls] = cb->callout_flags;
    l->start[l->calls] = cb->start_match;
  }
  l->calls++;
  return l->calls == l->fail_at ? l->fail_rc : 0;
}

/* Compiles `pattern`, JIT-compiles it, and matches `subject` from 0
   through pcre2_match with `options`, or through pcre2_jit_match when
   `jit_match` is set. Returns the match code; `ov` gets the match's
   start and end. */
static int jit_path(const char *pattern, const char *subject, uint32_t options, int jit_match,
                    struct jit_log *l, PCRE2_SIZE ov[2]) {
  int errcode;
  PCRE2_SIZE erroff;
  pcre2_code *code =
      pcre2_compile((PCRE2_SPTR)pattern, PCRE2_ZERO_TERMINATED, 0, &errcode, &erroff, NULL);
  if (code == NULL) return -9999;
  int rc = pcre2_jit_compile(code, PCRE2_JIT_COMPLETE);
  if (rc != 0) {
    pcre2_code_free(code);
    return -9998;
  }
  pcre2_match_data *md = pcre2_match_data_create_from_pattern(code, NULL);
  pcre2_match_context *mc = pcre2_match_context_create(NULL);
  pcre2_set_callout(mc, jit_log_fn, l);
  rc = jit_match ? pcre2_jit_match(code, (PCRE2_SPTR)subject, strlen(subject), 0, options, md, mc)
                 : pcre2_match(code, (PCRE2_SPTR)subject, strlen(subject), 0, options, md, mc);
  if (rc > 0) {
    ov[0] = pcre2_get_ovector_pointer(md)[0];
    ov[1] = pcre2_get_ovector_pointer(md)[1];
  }
  pcre2_match_context_free(mc);
  pcre2_match_data_free(md);
  pcre2_code_free(code);
  return rc;
}

/* Appends "number@pattern_position+next_item_length;" to the trace. */
static int items_fn(pcre2_callout_enumerate_block *cb, void *data) {
  (void)data;
  out("%u@%zu+%zu;", cb->callout_number, (size_t)cb->pattern_position,
      (size_t)cb->next_item_length);
  return 0;
}

/* Appends "start_match@current_position;" to the trace. */
static int positions_fn(pcre2_callout_block *cb, void *data) {
  (void)data;
  out("%zu@%zu;", (size_t)cb->start_match, (size_t)cb->current_position);
  return 0;
}

/* Matches `subject` with pcre2_dfa_match, tracing each callout's
   start_match and current_position, and returns the match code. */
static int dfa_positions(const char *pattern, const char *subject) {
  int errcode;
  PCRE2_SIZE erroff;
  pcre2_code *code =
      pcre2_compile((PCRE2_SPTR)pattern, PCRE2_ZERO_TERMINATED, 0, &errcode, &erroff, NULL);
  if (code == NULL) return -9999;
  pcre2_match_data *md = pcre2_match_data_create_from_pattern(code, NULL);
  pcre2_match_context *mc = pcre2_match_context_create(NULL);
  pcre2_set_callout(mc, positions_fn, NULL);
  trace_len = 0;
  trace[0] = 0;
  int ws[1000];
  int rc = pcre2_dfa_match(code, (PCRE2_SPTR)subject, strlen(subject), 0, 0, md, mc, ws,
                           sizeof ws / sizeof ws[0]);
  pcre2_match_context_free(mc);
  pcre2_match_data_free(md);
  pcre2_code_free(code);
  return rc;
}

/* Appends "c<number>@current_position;" to the trace. */
static int numbered_fn(pcre2_callout_block *cb, void *data) {
  (void)data;
  out("c%u@%zu;", cb->callout_number, (size_t)cb->current_position);
  return 0;
}

/* Matches `subject` from 0 with pcre2_match, JIT-compiling the pattern
   first when `jit` is set, tracing each callout's number and
   current_position. Returns the match code (-9998 when JIT compilation
   fails); `ov` gets the match's start and end. */
static int numbered_trace(const char *pattern, const char *subject, int jit, PCRE2_SIZE ov[2]) {
  int errcode;
  PCRE2_SIZE erroff;
  pcre2_code *code =
      pcre2_compile((PCRE2_SPTR)pattern, PCRE2_ZERO_TERMINATED, 0, &errcode, &erroff, NULL);
  if (code == NULL) return -9999;
  if (jit && pcre2_jit_compile(code, PCRE2_JIT_COMPLETE) != 0) {
    pcre2_code_free(code);
    return -9998;
  }
  pcre2_match_data *md = pcre2_match_data_create_from_pattern(code, NULL);
  pcre2_match_context *mc = pcre2_match_context_create(NULL);
  pcre2_set_callout(mc, numbered_fn, NULL);
  trace_len = 0;
  trace[0] = 0;
  int rc = pcre2_match(code, (PCRE2_SPTR)subject, strlen(subject), 0, 0, md, mc);
  if (rc > 0) {
    ov[0] = pcre2_get_ovector_pointer(md)[0];
    ov[1] = pcre2_get_ovector_pointer(md)[1];
  }
  pcre2_match_context_free(mc);
  pcre2_match_data_free(md);
  pcre2_code_free(code);
  return rc;
}

int main(void) {
  /* The layouts: pcre2.h's offsets on LP64, which cg-pcre2-capi's
     CalloutBlock and CalloutEnumerateBlock also assert. The traces below
     read every field through the header, so a different layout in the
     library shows there too. */
  if (sizeof(void *) == 8) {
    CHECK(offsetof(pcre2_callout_block, version) == 0);
    CHECK(offsetof(pcre2_callout_block, callout_number) == 4);
    CHECK(offsetof(pcre2_callout_block, capture_top) == 8);
    CHECK(offsetof(pcre2_callout_block, capture_last) == 12);
    CHECK(offsetof(pcre2_callout_block, offset_vector) == 16);
    CHECK(offsetof(pcre2_callout_block, mark) == 24);
    CHECK(offsetof(pcre2_callout_block, subject) == 32);
    CHECK(offsetof(pcre2_callout_block, subject_length) == 40);
    CHECK(offsetof(pcre2_callout_block, start_match) == 48);
    CHECK(offsetof(pcre2_callout_block, current_position) == 56);
    CHECK(offsetof(pcre2_callout_block, pattern_position) == 64);
    CHECK(offsetof(pcre2_callout_block, next_item_length) == 72);
    CHECK(offsetof(pcre2_callout_block, callout_string_offset) == 80);
    CHECK(offsetof(pcre2_callout_block, callout_string_length) == 88);
    CHECK(offsetof(pcre2_callout_block, callout_string) == 96);
    CHECK(offsetof(pcre2_callout_block, callout_flags) == 104);
    CHECK(sizeof(pcre2_callout_block) == 112);
    CHECK(offsetof(pcre2_callout_enumerate_block, version) == 0);
    CHECK(offsetof(pcre2_callout_enumerate_block, pattern_position) == 8);
    CHECK(offsetof(pcre2_callout_enumerate_block, next_item_length) == 16);
    CHECK(offsetof(pcre2_callout_enumerate_block, callout_number) == 24);
    CHECK(offsetof(pcre2_callout_enumerate_block, callout_string_offset) == 32);
    CHECK(offsetof(pcre2_callout_enumerate_block, callout_string_length) == 40);
    CHECK(offsetof(pcre2_callout_enumerate_block, callout_string) == 48);
    CHECK(sizeof(pcre2_callout_enumerate_block) == 56);
  } else {
    printf("SKIP layout: not an LP64 target\n");
  }

  /* Numbered callouts (testoutput2, /(abc)(?C)de(?C1)f/I). */
  struct run r = {.pattern = "(abc)(?C)de(?C1)f"};
  snippet("numbered", r, 0, "123abcdef",
          "--->123abcdef\n"
          "  0    ^  ^       d\n"
          "  1    ^    ^     f\n"
          " 0: abcdef\n"
          " 1: abc\n");
  r.capture = 1;
  snippet("numbered callout_capture", r, 0, "123abcdef",
          "Callout 0: last capture = 1\n"
          " 1: abc\n"
          "--->123abcdef\n"
          "       ^  ^       d\n"
          "Callout 1: last capture = 1\n"
          " 1: abc\n"
          "--->123abcdef\n"
          "       ^    ^     f\n"
          " 0: abcdef\n"
          " 1: abc\n");
  /* A positive return fails at that point (callout_fail=1). */
  r = (struct run){.pattern = "(abc)(?C)de(?C1)f", .fail_number = 1, .fail_rc = 1};
  snippet("numbered callout_fail", r, 0, "123abcdef",
          "--->123abcdef\n"
          "  0    ^  ^       d\n"
          "  1    ^    ^     f\n"
          "No match\n");
  /* Captures through a backtrack (/(?:(a)+(?C1)bb|aa(?C2)b)/). */
  r = (struct run){.pattern = "(?:(a)+(?C1)bb|aa(?C2)b)", .capture = 1};
  snippet("captures after backtracking", r, 0, "aab",
          "Callout 1: last capture = 1\n"
          " 1: a\n"
          "--->aab\n"
          "    ^ ^     b\n"
          "Callout 1: last capture = 1\n"
          " 1: a\n"
          "--->aab\n"
          "    ^^      b\n"
          "Callout 2: last capture = 0\n"
          "--->aab\n"
          "    ^ ^     b\n"
          " 0: aab\n");
  /* Captures beyond capture_top are unset; a recursion's captures are
     its own (/(?1)(?C1)((a)(?C2)){0}/). */
  r = (struct run){.pattern = "(?1)(?C1)((a)(?C2)){0}", .capture = 1};
  snippet("recursion", r, 0, "aab",
          "Callout 2: last capture = 2\n"
          " 1: <unset>\n"
          " 2: a\n"
          "--->aab\n"
          "    ^^      ){0}\n"
          "Callout 1: last capture = 0\n"
          "--->aab\n"
          "    ^^      (\n"
          " 0: a\n");

  /* String callouts (/^a(b)c(?C"AB")def/ and /^a(b)c(?C{AB})def/). */
  r = (struct run){.pattern = "^a(b)c(?C\"AB\")def"};
  snippet("string", r, 0, "abcdef",
          "Callout (10): \"AB\"\n"
          "--->abcdef\n"
          "    ^  ^       d\n"
          " 0: abcdef\n"
          " 1: b\n");
  r = (struct run){.pattern = "^a(b)c(?C{AB})def", .capture = 1};
  snippet("string callout_capture", r, 0, "abcdef",
          "Callout (10): {AB} last capture = 1\n"
          " 1: b\n"
          "--->abcdef\n"
          "    ^  ^       d\n"
          " 0: abcdef\n"
          " 1: b\n");

  /* Automatic callouts (/abcde/auto_callout, /(abc|def)x/auto_callout). */
  r = (struct run){.pattern = "abcde"};
  snippet("auto", r, PCRE2_AUTO_CALLOUT, "abcde",
          "--->abcde\n"
          " +0 ^         a\n"
          " +1 ^^        b\n"
          " +2 ^ ^       c\n"
          " +3 ^  ^      d\n"
          " +4 ^   ^     e\n"
          " +5 ^    ^    End of pattern\n"
          " 0: abcde\n");
  r = (struct run){.pattern = "(abc|def)x"};
  snippet("auto alternation", r, PCRE2_AUTO_CALLOUT, "defx",
          "--->defx\n"
          " +0 ^        (\n"
          " +1 ^        a\n"
          " +5 ^        d\n"
          " +6 ^^       e\n"
          " +7 ^ ^      f\n"
          " +8 ^  ^     )\n"
          " +9 ^  ^     x\n"
          "+10 ^   ^    End of pattern\n"
          " 0: defx\n"
          " 1: def\n");
  /* The mark is the last one passed, through backtracking
     (/^(a(*:A)(d|e(*:B))z|aeq)/auto_callout). */
  r = (struct run){.pattern = "^(a(*:A)(d|e(*:B))z|aeq)"};
  snippet("auto mark", r, PCRE2_AUTO_CALLOUT, "aeqwerty",
          "--->aeqwerty\n"
          " +0 ^            ^\n"
          " +1 ^            (\n"
          " +2 ^            a\n"
          " +3 ^^           (*:A)\n"
          " +8 ^^           (\n"
          "Latest Mark: A\n"
          " +9 ^^           d\n"
          "+11 ^^           e\n"
          "+12 ^ ^          (*:B)\n"
          "+17 ^ ^          )\n"
          "Latest Mark: B\n"
          "+18 ^ ^          z\n"
          "+20 ^            a\n"
          "+21 ^^           e\n"
          "+22 ^ ^          q\n"
          "+23 ^  ^         )\n"
          "+24 ^  ^         End of pattern\n"
          " 0: aeq\n"
          " 1: aeq\n");
  /* An automatic callout moved past an option setting that changes
     nothing, to the end of the pattern, has length 0, so pcre2test
     prints "End of pattern"; libpcre2 10.49 reports length 4 there
     (ABI-054). */
  r = (struct run){.pattern = "a(?i)"};
  snippet("auto moved to the end", r, PCRE2_AUTO_CALLOUT | PCRE2_CASELESS, "a",
          "--->a\n"
          " +0 ^     a\n"
          " +5 ^^    End of pattern\n"
          " 0: a\n");

  /* An explicit (?C255) under PCRE2_AUTO_CALLOUT is called, then the
     automatic callout at the end of the pattern: three calls through
     either matcher, where libpcre2 10.49 drops the explicit one and makes
     two (ABI-056). */
  for (int dfa = 0; dfa < 2; dfa++) {
    r = (struct run){.pattern = "b(?C255)", .dfa = dfa};
    snippet(dfa ? "auto with explicit 255, dfa" : "auto with explicit 255", r, PCRE2_AUTO_CALLOUT,
            "b",
            "--->b\n"
            " +0 ^     b\n"
            " +8 ^^    End of pattern\n"
            " +8 ^^    End of pattern\n"
            " 0: b\n");
  }

  /* pcre2_dfa_match calls the callout too (testoutput6). */
  r = (struct run){.pattern = "^ab(?C'first')cd(?C\"second\")ef", .dfa = 1};
  snippet("dfa string", r, 0, "abcdefg",
          "Callout (7): 'first'\n"
          "--->abcdefg\n"
          "    ^ ^         c\n"
          "Callout (20): \"second\"\n"
          "--->abcdefg\n"
          "    ^   ^       e\n"
          " 0: abcdef\n");
  r = (struct run){.pattern = "abc(?C1)xyz", .dfa = 1};
  snippet("dfa numbered", r, 0, "123abcxyz999",
          "--->123abcxyz999\n"
          "  1    ^  ^          x\n"
          " 0: abcxyz\n");

  /* pcre2_dfa_match: a callout in a lookbehind reports the position the
     lookbehind stepped back to as its start_match. A branch of length
     zero steps back 3 here; libpcre2 10.49 steps back by the two code
     units after the branch's first opcode: for a callout its pattern
     offset (10 and 9 below), for an empty branch the bracket's closing
     link (19 below), so it reports 0 in each of the first three
     (ABI-057). A fixed-length branch alone steps back its length, as
     upstream. */
  {
    static const struct {
      const char *pattern;
      int rc;
      const char *want;
    } zlb[] = {
        {"x(?<=(?C2)$)", 1, "0@1;0@2;0@3;1@4;2@5;3@6;"},
        {"(?<=(?C2)(?!))", PCRE2_ERROR_NOMATCH, "0@0;0@1;0@2;0@3;1@4;2@5;3@6;"},
        {"x(?<=xx(?C1)|)$", 1, "0@2;0@3;1@4;2@5;3@6;"},
        {"x(?<=xx(?C1))$", 1, "0@2;1@3;2@4;3@5;4@6;"},
    };
    for (size_t i = 0; i < sizeof zlb / sizeof zlb[0]; i++) {
      int rc = dfa_positions(zlb[i].pattern, "xxxxxx");
      int same = rc == zlb[i].rc && strcmp(trace, zlb[i].want) == 0;
      printf("%s dfa zero-length lookbehind %s\n", same ? "ok  " : "FAIL", zlb[i].pattern);
      if (!same) {
        failures++;
        printf("--- want %d %s\n--- got %d %s\n", zlb[i].rc, zlb[i].want, rc, trace);
      }
    }
  }

  /* A (*SKIP:NAME) that finds no mark is ignored, and the callouts before
     it are not called again: once each, without and with JIT. libpcre2
     10.49's interpreter runs the whole attempt again with the verb
     ignored, so it calls them twice ("c1@0;c1@0;" and
     "c1@0;c2@1;c1@0;c2@1;c3@1;"); its JIT calls them once (ABI-058). */
  {
    static const struct {
      const char *pattern;
      const char *want;
    } skips[] = {
        {"(?C1)a(*SKIP:A)b|ac", "c1@0;"},
        {"(?C1)a(*SKIP:A)(?C2)b|a(?C3)c", "c1@0;c2@1;c3@1;"},
    };
    for (size_t i = 0; i < sizeof skips / sizeof skips[0]; i++) {
      for (int jit = 0; jit < 2; jit++) {
        PCRE2_SIZE ov[2] = {99, 99};
        int rc = numbered_trace(skips[i].pattern, "ac", jit, ov);
        if (rc == -9998) continue; /* no JIT here: the interpreter's trace was checked */
        int same = rc == 1 && ov[0] == 0 && ov[1] == 2 && strcmp(trace, skips[i].want) == 0;
        printf("%s unmatched skip:name%s %s\n", same ? "ok  " : "FAIL", jit ? ", jit" : "",
               skips[i].pattern);
        if (!same) {
          failures++;
          printf("--- want 1 0..2 %s\n--- got %d %zu..%zu %s\n", skips[i].want, rc, (size_t)ov[0],
                 (size_t)ov[1], trace);
        }
      }
    }
  }

  /* pcre2_dfa_match: a repeated call is upstream's bare OP_RECURSE copies,
     whose states come before a bracket's, which orders the callouts and
     makes the recursion loop fail the match before the backreference
     (#2466). Checked against libpcre2 10.49. */
  {
    static const struct {
      const char *pattern;
      const char *subject;
      int rc;
      const char *want;
    } rep[] = {
        /* Three matches in an ovector of one pair: rc 0. A callout in a
           recursion starts where the recursion does. */
        {"(?:a|)(?C1)|.(?R){2}", "ac", 0, "0@0;1@1;2@2;2@2;1@1;2@2;2@2;0@1;2@2;"},
        {"(?:(?R){2}|\\1(a))", "bb", PCRE2_ERROR_RECURSELOOP, ""},
        {"(?:(?:(?R)){2}|\\1(a))", "bb", PCRE2_ERROR_DFA_UITEM, ""},
    };
    for (size_t i = 0; i < sizeof rep / sizeof rep[0]; i++) {
      int rc = dfa_positions(rep[i].pattern, rep[i].subject);
      int same = rc == rep[i].rc && strcmp(trace, rep[i].want) == 0;
      printf("%s dfa repeated call %s\n", same ? "ok  " : "FAIL", rep[i].pattern);
      if (!same) {
        failures++;
        printf("--- want %d %s\n--- got %d %s\n", rep[i].rc, rep[i].want, rc, trace);
      }
    }
  }

  /* Negative: a negative return aborts the match with that code. */
  r = (struct run){.pattern = "(abc)(?C)de(?C1)f", .fail_number = 1, .fail_rc = PCRE2_ERROR_CALLOUT};
  trace_len = 0;
  CHECK(match(&r, 0, "123abcdef") == PCRE2_ERROR_CALLOUT);
  CHECK(r.calls == 2);
  r = (struct run){.pattern = "a(?C7)", .fail_number = 7, .fail_rc = -12345};
  CHECK(match(&r, 0, "xa") == -12345);
  /* Negative: a callout that overwrites its ovector and block fields
     changes nothing the matcher reads: the second callout still sees
     both captures and the match is right. */
  r = (struct run){.pattern = "(a)(?C1)(b)(?C2)", .scribble = 1, .capture = 1};
  snippet("scribbling callout", r, 0, "ab",
          "Callout 1: last capture = 1\n"
          " 1: a\n"
          "--->ab\n"
          "    ^^     (\n"
          "Callout 2: last capture = 2\n"
          " 1: a\n"
          " 2: b\n"
          "--->ab\n"
          "    ^ ^    End of pattern\n"
          " 0: ab\n"
          " 1: a\n"
          " 2: b\n");
  /* Without a callout function, callout points do nothing. */
  {
    int errcode;
    PCRE2_SIZE erroff;
    pcre2_code *code = pcre2_compile((PCRE2_SPTR) "a(?C1)b", PCRE2_ZERO_TERMINATED,
                                     PCRE2_AUTO_CALLOUT, &errcode, &erroff, NULL);
    pcre2_match_data *md = pcre2_match_data_create_from_pattern(code, NULL);
    pcre2_match_context *mc = pcre2_match_context_create(NULL);
    CHECK(pcre2_match(code, (PCRE2_SPTR) "ab", 2, 0, 0, md, NULL) == 1);
    CHECK(pcre2_match(code, (PCRE2_SPTR) "ab", 2, 0, 0, md, mc) == 1);
    pcre2_set_callout(mc, callout_fn, NULL);
    CHECK(pcre2_set_callout(mc, NULL, NULL) == 0);
    CHECK(pcre2_match(code, (PCRE2_SPTR) "ab", 2, 0, 0, md, mc) == 1);
    pcre2_match_context_free(mc);
    pcre2_match_data_free(md);
    pcre2_code_free(code);
  }

  /* pcre2_substitute's matches call the callout, as pcre2_match's do;
     a negative return ends the substitution with that code. */
  {
    int errcode;
    PCRE2_SIZE erroff;
    pcre2_code *code = pcre2_compile((PCRE2_SPTR) "b(?C1)", PCRE2_ZERO_TERMINATED, 0, &errcode,
                                     &erroff, NULL);
    pcre2_match_data *md = pcre2_match_data_create_from_pattern(code, NULL);
    pcre2_match_context *mc = pcre2_match_context_create(NULL);
    struct run sr = {.pattern = "b(?C1)"};
    pcre2_set_callout(mc, callout_fn, &sr);
    PCRE2_UCHAR buf[64];
    PCRE2_SIZE blen = sizeof buf;
    trace_len = 0;
    int rc = pcre2_substitute(code, (PCRE2_SPTR) "abcb", 4, 0, PCRE2_SUBSTITUTE_GLOBAL, md, mc,
                              (PCRE2_SPTR) "x", 1, buf, &blen);
    CHECK(rc == 2);
    CHECK(sr.calls == 2);
    CHECK(blen == 4 && memcmp(buf, "axcx", 4) == 0);
    sr = (struct run){.pattern = "b(?C1)", .fail_number = 1, .fail_rc = PCRE2_ERROR_CALLOUT};
    blen = sizeof buf;
    rc = pcre2_substitute(code, (PCRE2_SPTR) "abcb", 4, 0, PCRE2_SUBSTITUTE_GLOBAL, md, mc,
                          (PCRE2_SPTR) "x", 1, buf, &blen);
    CHECK(rc == PCRE2_ERROR_CALLOUT);
    pcre2_match_context_free(mc);
    pcre2_match_data_free(md);
    pcre2_code_free(code);
  }

  /* The JIT path (ABI-008): with a callout function set, a JIT-compiled
     pattern's callouts are the normal matcher's, through pcre2_match and
     pcre2_jit_match alike. callout_flags is the matcher's, where
     libpcre2 10.49's JIT gives 0: on xxabcx the first callout carries
     PCRE2_CALLOUT_STARTMATCH (the attempt at 2 follows a failed one).
     start_match after \K, and a result that depends on a callout's
     return, are its interpreter's too. */
  for (int jm = 0; jm < 2; jm++) {
    PCRE2_SIZE ov[2] = {0, 0};
    struct jit_log l = {0};
    CHECK(jit_path("(?C1)abc(?C2)", "xxabcx", 0, jm, &l, ov) == 1);
    CHECK(l.calls == 2 && l.flags[0] == PCRE2_CALLOUT_STARTMATCH && l.flags[1] == 0);
    l = (struct jit_log){0};
    CHECK(jit_path("a\\Kb(?C1)c", "abc", 0, jm, &l, ov) == 1);
    CHECK(l.calls == 1 && l.start[0] == 0 && ov[0] == 1 && ov[1] == 3);
    l = (struct jit_log){.fail_at = 1, .fail_rc = 1};
    CHECK(jit_path("\\d+(?C1)\\b", "123 45", 0, jm, &l, ov) == 1);
    CHECK(l.calls == 4 && ov[0] == 1 && ov[1] == 3);
  }
  {
    /* pcre2_match with PCRE2_NO_JIT gives the same flags. */
    PCRE2_SIZE ov[2] = {0, 0};
    struct jit_log l = {0};
    CHECK(jit_path("(?C1)abc(?C2)", "xxabcx", PCRE2_NO_JIT, 0, &l, ov) == 1);
    CHECK(l.calls == 2 && l.flags[0] == PCRE2_CALLOUT_STARTMATCH && l.flags[1] == 0);
  }

  /* pcre2_callout_enumerate (testoutput2, callout_info). */
  {
    enum_pattern = "(?C`a``b`)(?C'a''b')(?C\"a\"\"b\")(?C^a^^b^)(?C%a%%b%)(?C#a##b#)"
                   "(?C$a$$b$)(?C{a}}b})";
    int errcode;
    PCRE2_SIZE erroff;
    pcre2_code *code = pcre2_compile((PCRE2_SPTR)enum_pattern, PCRE2_ZERO_TERMINATED, 0, &errcode,
                                     &erroff, NULL);
    trace_len = 0;
    trace[0] = 0;
    CHECK(pcre2_callout_enumerate(code, enumerate_fn, NULL) == 0);
    const char *want = "Callout `a`b`  (\n"
                       "Callout 'a'b'  (\n"
                       "Callout \"a\"b\"  (\n"
                       "Callout ^a^b^  (\n"
                       "Callout %a%b%  (\n"
                       "Callout #a#b#  (\n"
                       "Callout $a$b$  (\n"
                       "Callout {a}b}  \n";
    CHECK(strcmp(trace, want) == 0);
    /* A non-zero return stops the walk and is returned. */
    int stop_after = 2;
    trace_len = 0;
    CHECK(pcre2_callout_enumerate(code, enumerate_fn, &stop_after) == 42);
    CHECK(strcmp(trace, "Callout `a`b`  (\nCallout 'a'b'  (\n") == 0);
    pcre2_code_free(code);

    /* Numbered callouts. A callout in a group with a counted repeat is
       listed once, where upstream lists each copy it compiles (ABI-012). */
    enum_pattern = "(?C1)a(?C)(?:b(?C2)){2}";
    code = pcre2_compile((PCRE2_SPTR)enum_pattern, PCRE2_ZERO_TERMINATED, 0, &errcode, &erroff,
                         NULL);
    trace_len = 0;
    CHECK(pcre2_callout_enumerate(code, enumerate_fn, NULL) == 0);
    CHECK(strcmp(trace, "Callout 1  a\nCallout 0  (?:\nCallout 2  ){2}\n") == 0);
    pcre2_code_free(code);

    code = pcre2_compile((PCRE2_SPTR) "ab", PCRE2_ZERO_TERMINATED, PCRE2_AUTO_CALLOUT, &errcode,
                         &erroff, NULL);
    int count = 0;
    CHECK(pcre2_callout_enumerate(code, counting_fn, &count) == 0);
    CHECK(count == 3);
    pcre2_code_free(code);

    /* A {0} item is compiled and jumped over, as upstream's OP_SKIPZERO
       group, so its callouts are listed, with a recursion guard or
       without one (#1761). */
    for (int guarded = 0; guarded < 2; guarded++) {
      pcre2_compile_context *cc = pcre2_compile_context_create(NULL);
      if (guarded) pcre2_set_compile_recursion_guard(cc, never_refuse, NULL);
      enum_pattern = "x((?C2)a){0}y";
      code = pcre2_compile((PCRE2_SPTR)enum_pattern, PCRE2_ZERO_TERMINATED, 0, &errcode, &erroff,
                           cc);
      trace_len = 0;
      trace[0] = 0;
      CHECK(pcre2_callout_enumerate(code, enumerate_fn, NULL) == 0);
      CHECK(strcmp(trace, "Callout 2  a\n") == 0);
      pcre2_code_free(code);
      code = pcre2_compile((PCRE2_SPTR) "x(a){0}y", PCRE2_ZERO_TERMINATED, PCRE2_AUTO_CALLOUT,
                           &errcode, &erroff, cc);
      count = 0;
      CHECK(pcre2_callout_enumerate(code, counting_fn, &count) == 0);
      CHECK(count == 6);
      pcre2_code_free(code);
      pcre2_compile_context_free(cc);
    }

    /* The moved final automatic callout has length 0 (ABI-054). */
    {
      static const struct {
        const char *pattern;
        uint32_t options;
        size_t position;
      } moved[] = {
          {"a(?i)", PCRE2_CASELESS, 5},
          {"(?s)", PCRE2_DOTALL, 4},
          {"a(?)", 0, 4},
      };
      for (size_t i = 0; i < sizeof moved / sizeof moved[0]; i++) {
        code = pcre2_compile((PCRE2_SPTR)moved[i].pattern, PCRE2_ZERO_TERMINATED,
                             PCRE2_AUTO_CALLOUT | moved[i].options, &errcode, &erroff, NULL);
        size_t last[2] = {99, 99};
        CHECK(pcre2_callout_enumerate(code, last_item_fn, last) == 0);
        CHECK(last[0] == moved[i].position && last[1] == 0);
        pcre2_code_free(code);
      }
    }

    /* An explicit (?C255) under PCRE2_AUTO_CALLOUT is kept, as
       pcre2callout describes; libpcre2 10.49 takes it for an automatic
       callout and drops it, listing only "1@12+1;255@13+0;" (ABI-056). */
    code = pcre2_compile((PCRE2_SPTR) "(?C255)(?C1)a", PCRE2_ZERO_TERMINATED, PCRE2_AUTO_CALLOUT,
                         &errcode, &erroff, NULL);
    trace_len = 0;
    trace[0] = 0;
    CHECK(pcre2_callout_enumerate(code, items_fn, NULL) == 0);
    CHECK(strcmp(trace, "255@7+0;1@12+1;255@13+0;") == 0);
    pcre2_code_free(code);

    /* Negative: NULL code. */
    CHECK(pcre2_callout_enumerate(NULL, counting_fn, &count) == PCRE2_ERROR_NULL);
  }

  return report();
}
