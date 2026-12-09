/*
 * bench/cg-pcre2-bench.c: the cg-pcre2 benchmark program (bench/README.md,
 * design 9). It is built against Wolfi's pcre2-dev headers and libpcre2-8,
 * like the consumers, so the same binary measures libpcre2-8 and, with
 * LD_LIBRARY_PATH pointing at cg-pcre2's libpcre2-8.so.0, cg-pcre2, through the
 * same C ABI. ci/bench.sh runs it once per library and mode and compares
 * the results.
 *
 * Usage: cg-pcre2-bench --lib NAME [--mode interp|jit] [--size N[K|M]]
 *          [--reps N] [--only GLOB[,GLOB...]] [--corpus FILE]...
 *          [--expect pcre2|cg-pcre2] [--perturb]
 *        cg-pcre2-bench --list | --version
 *
 * Each workload prints one TSV line on stdout:
 *
 *   library  mode  workload  value  unit  count
 *
 * value is the median of --reps timed runs (after one untimed warm-up run
 * that also yields the count). count is the number of matches (or of
 * patterns compiled), which must be the same for every library and mode;
 * for the catastrophic workloads it is `rc=N`, the return code, which may
 * legitimately differ. Progress and errors go to stderr. --perturb adds one
 * to the first count printed, for ci/bench.sh's self-test of its
 * MISMATCH check.
 *
 * Mode jit calls pcre2_jit_compile(PCRE2_JIT_COMPLETE) after each compile
 * and matches with pcre2_jit_match (falling back to pcre2_match where the
 * JIT compile failed), with a JIT stack of up to 8 MB assigned, as the
 * consumers that use the JIT do. cg-pcre2 runs its normal matcher for both
 * calls (design 4.7). The DFA workloads run in mode interp only: a
 * selection of only those prints no line in mode jit, and is not an error.
 *
 * Exit status: 0, 1 for a usage error, 2 when a workload fails (a pattern
 * does not compile, a match returns an unexpected error, or the timed runs
 * disagree on the count).
 */
#define _POSIX_C_SOURCE 200809L
#define PCRE2_CODE_UNIT_WIDTH 8
#include <fnmatch.h>
#include <stdarg.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <time.h>
#include <pcre2.h>

/* ------------------------------------------------------------ workloads */

enum kind {
  K_SCAN,      /* every match over a generated text: MB/s */
  K_CALLS,     /* many calls on a short subject: ns per call */
  K_BACKTRACK, /* one backtracking-heavy call: ms per call */
  K_CATA,      /* catastrophic: ms per call, return code may differ */
  K_COMPILE,   /* the generated compile pattern: us per pattern */
  K_CORPUS,    /* every pattern of a --corpus file: us per pattern */
  K_DFA,       /* pcre2_dfa_match over a generated text: MB/s */
  K_SUBST,     /* global pcre2_substitute over a generated text: MB/s */
  K_PARTIAL    /* the text in chunks, with a partial-match option: MB/s */
};

/* T_UTF8_BAD: T_UTF8 with invalid sequences spread through it. */
enum text { T_ASCII, T_UTF8, T_UTF8_BAD };

#define W_OVEC1 1u    /* match data with one pair */
#define W_NOCHECK 2u  /* PCRE2_NO_UTF_CHECK on every call after the first */
#define W_OWN_MD 4u   /* K_CALLS with `pattern2`: match data per pattern */
#define W_JIT_WALK 8u /* W_NOCHECK for pcre2_match only: pcre2_jit_match
                         calls never pass it, as GLib's (#1253) */
#define W_CALLOUT 16u /* K_SCAN: a pcre2_set_callout callback returning 0 */
#define W_SUB_CALLOUT 32u /* K_SUBST: a pcre2_set_substitute_callout
                             callback returning 0 */
#define W_SUB_SKIP 64u /* the same, returning 1 (skip) on every third */

struct workload {
  const char *name;
  enum kind kind;
  const char *pattern;
  uint32_t options; /* compile options */
  enum text text;   /* K_SCAN, K_DFA, K_SUBST */
  unsigned flags;
  /* K_CALLS, K_BACKTRACK, K_CATA: the subject is `unit` `repeat` times,
     then `suffix`. */
  /* K_SUBST: `unit` is the replacement and `repeat` the substitute
     options besides PCRE2_SUBSTITUTE_GLOBAL. */
  /* K_PARTIAL: `repeat` is PCRE2_PARTIAL_SOFT or PCRE2_PARTIAL_HARD. */
  const char *unit;
  int repeat;
  const char *suffix;
  const char *what; /* --list */
  /* K_CALLS: a second pattern, called in turn with `pattern` on the same
     subject, both on one match data unless W_OWN_MD (#265). */
  const char *pattern2;
};

#define WATSON "\xd0\x92\xd0\xb0\xd1\x82\xd1\x81\xd0\xbe\xd0\xbd" /* Ватсон */

#define SCAN(n, p, o, w) { n, K_SCAN, p, o, T_ASCII, 0, NULL, 0, NULL, w, NULL }
#define CATA(n, p, u, r, s, w) { n, K_CATA, p, 0, T_ASCII, 0, u, r, s, w, NULL }

static const struct workload workloads[] = {
  SCAN("sherlock", "Sherlock", 0, "a literal"),
  SCAN("sherlock-watson-i", "(?i)sherlock|watson", 0,
       "caseless alternation of literals"),
  SCAN("email", "\\w+@\\w+\\.com", 0, "classes around a literal"),
  SCAN("holmes-line-m", "^.*Holmes.*$", PCRE2_MULTILINE,
       "whole lines containing a literal"),
  SCAN("repeated-word", "\\b(\\w+) \\1\\b", 0, "a backreference (VM)"),
  SCAN("lookbehind-holmes", "(?<=Sherlock )Holmes", 0,
       "a literal after a lookbehind (VM)"),
  SCAN("lookahead-example", "\\b\\w+(?=@example)", 0,
       "a word before a lookahead (VM)"),
  SCAN("date", "[0-9]{4}-[0-9]{2}-[0-9]{2}", 0, "counted classes"),
  SCAN("long-word", "\\b\\w{12,}\\b", 0, "long words"),
  SCAN("the-of-line-m", "(?m)^the\\b.*\\bof$", 0,
       "anchored lines with word boundaries"),
  SCAN("ing-word", "[a-z]+ing\\b", 0, "a suffix after a class loop"),
  SCAN("holmes-watson-backref-i", "(?i)(holmes|watson).{0,20}\\1", 0,
       "a caseless backreference after a bounded gap (VM)"),
  { "utf8-watson", K_SCAN, "\\p{Lu}\\p{Ll}+ \xd0\x92\xd0\xb0\xd1\x82\xd1\x81"
    "\xd0\xbe\xd0\xbd", PCRE2_UTF, T_UTF8, 0, NULL, 0, NULL,
    "UTF mode on UTF-8 text, never PCRE2_NO_UTF_CHECK (interp: checked per call)",
    NULL },
  { "utf8-watson-nocheck", K_SCAN, "\\p{Lu}\\p{Ll}+ \xd0\x92\xd0\xb0\xd1\x82"
    "\xd1\x81\xd0\xbe\xd0\xbd", PCRE2_UTF, T_UTF8, W_NOCHECK, NULL, 0, NULL,
    "the same with PCRE2_NO_UTF_CHECK after the first call", NULL },
  { "utf8-jit-walk", K_SCAN, "(\\S+) (\\S+)", PCRE2_UTF, T_UTF8, W_JIT_WALK,
    NULL, 0, NULL,
    "word pairs in UTF mode; the jit runs never pass PCRE2_NO_UTF_CHECK "
    "(#1253)", NULL },
  { "utf8-dot", K_SCAN, "\\p{Lu}.{1,10} \xd0\x92\xd0\xb0\xd1\x82\xd1\x81"
    "\xd0\xbe\xd0\xbd", PCRE2_UTF, T_UTF8, 0, NULL, 0, NULL,
    "UTF mode with a counted `.`, never PCRE2_NO_UTF_CHECK (#330)", NULL },
  { "utf8-dot-nocheck", K_SCAN, "\\p{Lu}.{1,10} \xd0\x92\xd0\xb0\xd1\x82"
    "\xd1\x81\xd0\xbe\xd0\xbd", PCRE2_UTF, T_UTF8, W_NOCHECK, NULL, 0, NULL,
    "the same with PCRE2_NO_UTF_CHECK after the first call (#330)", NULL },
  { "utf8-dot-lines-nocheck", K_SCAN, "(?m)^\\p{Lu}.*\\p{Ll}$", PCRE2_UTF,
    T_UTF8, W_NOCHECK, NULL, 0, NULL,
    "whole lines with `.*`, PCRE2_NO_UTF_CHECK after the first call (#330)",
    NULL },
  { "email-groups-ovec1", K_SCAN, "(\\w+)@(\\w+)\\.(com|org)", 0, T_ASCII,
    W_OVEC1, NULL, 0, NULL,
    "groups, but match data with one pair (pcre2_match_data_create(1))",
    NULL },
  SCAN("prefilter-lookbehind-alt", "(?<=Sherlock )Holmes|Watson\\b", 0,
       "VM pattern with required literals (#187)"),
  SCAN("prefilter-foo-lookahead", "\\b(?:foo|bar|baz)\\w+(?=\\.)", 0,
       "VM pattern with a literal prefix set (#187)"),
  SCAN("group-atomic-date", "\\b(?>[0-9]{4})-[0-9]{2}", 0,
       "an atomic group before a literal (VM, #1361)"),
  SCAN("group-atomic-alt", "(?>Sherlock|Watson) \\w+", 0,
       "an atomic alternation (VM, #1361)"),
  SCAN("group-atomic-word-of", "\\b(?>\\w+) of\\b", 0,
       "an atomic class loop before a literal (VM, #1361)"),
  SCAN("group-lookahead-of", "\\b\\w+(?= of\\b)", 0,
       "a lookahead of more than one step (VM, #1361)"),
  SCAN("group-neg-lookahead-ing", "\\b(?!the\\b)\\w+ing\\b", 0,
       "a negative lookahead of more than one step (VM, #1361)"),
  SCAN("group-lookbehind-holmes", "(?<=\\bSherlock )Holmes", 0,
       "a lookbehind of more than one step (VM, #1361)"),
  SCAN("group-neg-lookbehind-the", "\\b\\w+(?<!\\bthe)\\b", 0,
       "a negative lookbehind of more than one step (VM, #1361)"),
  SCAN("verb-commit", "a+b?(*COMMIT)c+(*FAIL)", 0,
       "(*COMMIT) ends the search at the first a-run (VM, #1396)"),
  SCAN("verb-skip", "aaaaa(*SKIP)b|a+c", 0,
       "(*SKIP) moves the next start past the a-run (VM, #1396)"),
  SCAN("verb-then", "^(?:aaa(*THEN)\\w{6}|bbb(*THEN)\\w{5}|ccc(*THEN)\\w{4}|\\w{3})", 0,
       "(*THEN) tries the next alternative (VM, #1396)"),
  SCAN("refi-word-repeat", "(\\w+) \\1", PCRE2_CASELESS,
       "a caseless backreference: a repeated word, case aside (VM, #1410)"),
  SCAN("cond-paren", "( \\( )? [^()]+ (?(1) \\) |)", PCRE2_EXTENDED,
       "a conditional group: a run in parentheses only when it opened one "
       "(VM, #1458)"),
  SCAN("cond-quote-word", "\\b(\")?\\w+(?(1)\"|\\b)", 0,
       "a conditional group: a word quoted or bounded (VM, #1458)"),
  SCAN("count-alliteration", "\\b(\\w)\\w* \\1\\w*(?: \\1\\w*){1,3}", 0,
       "a counted group repeat: three to five words with one initial "
       "(VM, #1469)"),
  SCAN("count-letter-run", "(\\w)\\1{2,}", 0,
       "a backreference counted: a letter three times or more (VM, #1469)"),
  SCAN("count-null-she", "\\b(s|)\\1*he\\b", 0,
       "an empty-iteration check: a group that may match empty, repeated "
       "(VM, #1469)"),
  SCAN("cond-name-of", "(?:(?<t>the )|a )?(\\w+)(?(<t>) of| was)", 0,
       "a named conditional group picks the word after (VM, #1458)"),
  SCAN("lookcond-the-word", "\\b(?(?=the\\b)the \\w+|\\w+ing)\\b", 0,
       "an assertion condition: the word after \"the\", or a word in -ing "
       "(VM, #1530)"),
  SCAN("lookcond-not-sherlock", "\\b(?(?!Sherlock\\b)[A-Z]\\w+|Sherlock \\w+)", 0,
       "a negative assertion condition: a capitalized word, or Sherlock "
       "and the next (VM, #1530)"),
  SCAN("lookcond-behind-the", "\\b(?(?<=the )\\w+ of|[A-Z]\\w+)\\b", 0,
       "a lookbehind condition: \"the X of\" after \"the \", else a "
       "capitalized word (VM, #1530)"),
  SCAN("accept-name", "\\b(?:Holmes(*ACCEPT)|[A-Z]\\w+ [A-Z]\\w+)", 0,
       "(*ACCEPT) at the top level: Holmes alone, else a capitalized pair "
       "(VM, #1558)"),
  SCAN("accept-lookahead-ing", "\\b\\w+(?=ing\\b(*ACCEPT)|ed\\b)", 0,
       "(*ACCEPT) in a lookahead: a stem before -ing or -ed (VM, #1558)"),
  SCAN("accept-neg-lookahead", "\\b(?!th(*ACCEPT)e)\\w{3}\\b", 0,
       "(*ACCEPT) in a negative lookahead: a three-letter word not "
       "starting with th (VM, #1558)"),
  SCAN("recurse-word-pair", "\\b(?<w>\\w+) (?&w)\\b", 0,
       "a subroutine call: two words, the second through a call (VM, #1515)"),
  SCAN("recurse-nest", "\\b(\\w(?1)?\\w)\\b", 0,
       "nested recursion: a word of even length, one level a letter pair "
       "(VM, #1515)"),
  SCAN("recurse-inline-repeat", "(?:(\\w)|\\s)*(?1)\\.", 0,
       "a called group also run inline in a repeat, to a sentence's end "
       "(VM, #1515)"),
  { "refiu-word-repeat", K_SCAN, "(\\w+) \\1", PCRE2_UTF | PCRE2_CASELESS,
    T_ASCII, W_NOCHECK, NULL, 0, NULL,
    "the same in UTF mode, ASCII text (VM, #1437)", NULL },
  { "refiu-utf8-word-repeat", K_SCAN, "(\\w+) \\1", PCRE2_UTF | PCRE2_CASELESS,
    T_UTF8, W_NOCHECK, NULL, 0, NULL,
    "the same on UTF-8 text: a group's unit at or above 0x80, or K, k, S "
    "or s against one, bails to the VM (#1437, #1440)", NULL },
  { "refu-utf8-word-repeat", K_SCAN, "(\\w+) \\1", PCRE2_UTF,
    T_UTF8, W_NOCHECK, NULL, 0, NULL,
    "its case-sensitive control (#1440)", NULL },
  /* Native families landed after 2026-11-26 (#2050): each runs in
     cg-pcre2's native backtracking code on its text, not the VM. */
  SCAN("memo-ing-word", "\\b(?:(?>\\w)|\\w\\w)*ing\\b", 0,
       "memo points: native attempts while memoization warms up (BT-memo, "
       "#1734, #1896)"),
  SCAN("callout-ing-word", "\\b\\w+(?C1)ing\\b", 0,
       "a callout point, no callout function set (#1884)"),
  SCAN("napl-ing-word", "\\b(*napla:\\w+ing\\b)\\w+", 0,
       "a non-atomic lookahead: a word in -ing (#1877)"),
  SCAN("napl-verb-ing-stem", "\\b(*napla:(\\w+)ing\\b)(*PRUNE)\\1", 0,
       "a non-atomic lookahead, then a verb: the stem of a word in -ing "
       "(#1890)"),
  { "replit-utf8-on", K_SCAN, "( )\\x{43e}*\\x{43d}+\\1", PCRE2_UTF, T_UTF8,
    W_NOCHECK, NULL, 0, NULL,
    "repeated wide literals: a word of Cyrillic o's then n's (#2017)",
    NULL },
  SCAN("sr-ing-word", "\\b(*sr:\\w+)ing\\b", 0,
       "a script run outside UTF mode: a word in -ing (#1736)"),
  { "lbu-utf8-not-first-the", K_SCAN, "(?<!^)\\bthe\\b", PCRE2_UTF, T_UTF8,
    W_NOCHECK, NULL, 0, NULL,
    "a zero-length negative lookbehind in UTF mode (#1863)", NULL },
  { "lbu-utf8-wide-of", K_SCAN, "\\bof(?<!\\x{43e}f)\\b", PCRE2_UTF, T_UTF8,
    W_NOCHECK, NULL, 0, NULL,
    "a one-step lookbehind over a wide literal in UTF mode (#1809)", NULL },
  { "lbu-utf8-group-letter", K_SCAN, "\\b(?:the|and)\\b(?<=(\\w)\\w\\w)",
    PCRE2_UTF, T_UTF8, W_NOCHECK, NULL, 0, NULL,
    "a lookbehind group of one length in UTF mode: a word's first letter "
    "(#1914)", NULL },
  SCAN("vlb-after-short-word", "(?<=\\b(?:the|of|and) )\\w+", 0,
       "a variable-length lookbehind: the word after the, of or and (#1939)"),
  /* One-unit matches: every call's entry and exit, not a template (#2026). */
  SCAN("xg-one-unit", "\\X", 0,
       "\\X on English text: one-unit matches, native code's per-call "
       "entry (#2025, #2026)"),
  { "xg-utf8-one-unit", K_SCAN, "\\X", PCRE2_UTF, T_UTF8, W_NOCHECK, NULL, 0,
    NULL, "\\X in UTF mode on UTF-8 text: native code's per-call entry "
    "(#2025, #2026)", NULL },
  { "short-calls", K_CALLS, "^(\\d+)-(\\d+)$", 0, T_ASCII, 0,
    "1234567-890123", 1, "",
    "per-call overhead, 1M calls on a short subject", NULL },
  { "short-calls-2-patterns", K_CALLS, "(?i)^[a-z_][a-z0-9_]{2,31}$", 0,
    T_ASCII, 0, "user_4821", 1, "",
    "two patterns in turn on one match data, 1M calls (#265)",
    "^(\\d{4})-(\\d{2})" },
  { "short-calls-2-match-data", K_CALLS, "(?i)^[a-z_][a-z0-9_]{2,31}$", 0,
    T_ASCII, W_OWN_MD, "user_4821", 1, "",
    "the same, one match data per pattern (#265)",
    "^(\\d{4})-(\\d{2})" },
  { "backtrack", K_BACKTRACK, "(\\w+\\s?)*\\d$", 0, T_ASCII, 0,
    "abcde ", 4, "fgh", "backtracking-heavy, no match", NULL },
  { "compile-generated", K_COMPILE,
    "(?<y%d>\\d{4})-(\\d\\d)-(\\d\\d)|foo%d[a-z]+bar", 0, T_ASCII, 0, NULL,
    0, NULL, "pcre2_compile of 1000 generated patterns", NULL },
  { "compile-corpus", K_CORPUS, NULL, 0, T_ASCII, 0, NULL, 0, NULL,
    "pcre2_compile of every pattern of each --corpus file", NULL },
  { "dfa-date", K_DFA, "[0-9]{4}-[0-9]{2}-[0-9]{2}", 0, T_ASCII, 0, NULL, 0,
    NULL, "pcre2_dfa_match (#130)", NULL },
  { "dfa-sherlock-watson-i", K_DFA, "(?i)sherlock|watson", 0, T_ASCII, 0,
    NULL, 0, NULL, "pcre2_dfa_match (#130)", NULL },
  { "subst-watson-i", K_SUBST, "(?i)(sherlock|watson)", 0, T_ASCII, 0, "<$1>",
    0, NULL, "global substitute, a group in the replacement", NULL },
  { "subst-date-named", K_SUBST, "(?<y>\\d{4})-(?<m>\\d\\d)-(?<d>\\d\\d)", 0,
    T_ASCII, 0, "${d}/${m}/${y}", 0, NULL,
    "global substitute, named groups in the replacement", NULL },
  { "subst-case", K_SUBST, "(\\w+)@(\\w+)", 0, T_ASCII, 0, "\\U$2\\E at \\u$1",
    PCRE2_SUBSTITUTE_EXTENDED, NULL,
    "global substitute, extended replacement with case changes", NULL },
  { "subst-empty-lookahead", K_SUBST, "(?=Watson)", 0, T_ASCII, 0, "Dr. ",
    0, NULL, "global substitute of an empty match: the retry and the bumpalong",
    NULL },
  { "utf8-subst-case", K_SUBST, "\\p{Lu}\\p{Ll}+", PCRE2_UTF, T_UTF8, 0,
    "\\U$0", PCRE2_SUBSTITUTE_EXTENDED, NULL,
    "global substitute in UTF mode, upper-casing non-ASCII words", NULL },
  { "subst-callout-watson-i", K_SUBST, "(?i)(sherlock|watson)", 0, T_ASCII,
    W_SUB_CALLOUT, "<$1>", 0, NULL,
    "subst-watson-i with a substitute callout that accepts each one",
    NULL },
  { "subst-callout-skip-date", K_SUBST,
    "(?<y>\\d{4})-(?<m>\\d\\d)-(?<d>\\d\\d)", 0, T_ASCII, W_SUB_SKIP,
    "${d}/${m}/${y}", 0, NULL,
    "subst-date-named with a substitute callout that skips every third",
    NULL },
  { "callout-ing", K_SCAN, "\\b(?C1)[a-z]+(?C2)ing\\b", 0, T_ASCII,
    W_CALLOUT, NULL, 0, NULL,
    "numbered callouts before and inside a match, callback returns 0",
    NULL },
  { "callout-auto-email", K_SCAN, "\\w+@\\w+\\.com", PCRE2_AUTO_CALLOUT,
    T_ASCII, W_CALLOUT, NULL, 0, NULL,
    "PCRE2_AUTO_CALLOUT: a callout at every item, callback returns 0", NULL },
  { "partial-soft-ing", K_PARTIAL, "\\b[a-z]+ing\\b", 0, T_ASCII, 0, NULL,
    PCRE2_PARTIAL_SOFT, NULL,
    "PCRE2_PARTIAL_SOFT on 1000-byte chunks; a partial resumes with the next",
    NULL },
  { "partial-hard-ing", K_PARTIAL, "\\b[a-z]+ing\\b", 0, T_ASCII, 0, NULL,
    PCRE2_PARTIAL_HARD, NULL, "the same with PCRE2_PARTIAL_HARD", NULL },
  { "partial-hard-email", K_PARTIAL, "\\w+@\\w+\\.com", 0, T_ASCII, 0,
    NULL, PCRE2_PARTIAL_HARD, NULL,
    "PCRE2_PARTIAL_HARD on 1000-byte chunks, classes around a literal", NULL },
  { "utf8-invalid-watson", K_SCAN, "\\p{Lu}\\p{Ll}+ " WATSON,
    PCRE2_UTF | PCRE2_MATCH_INVALID_UTF, T_UTF8_BAD, 0, NULL, 0, NULL,
    "PCRE2_MATCH_INVALID_UTF on UTF-8 text with invalid sequences", NULL },
  { "utf8-invalid-dot", K_SCAN, "\\p{Lu}.{1,10} " WATSON,
    PCRE2_UTF | PCRE2_MATCH_INVALID_UTF, T_UTF8_BAD, 0, NULL, 0, NULL,
    "the same with a counted `.`", NULL },
  CATA("cata-alt-lookahead", "^(?:a|a)*(?=b)", "a", 28, "",
       "exponential alternation before a lookahead (#192)"),
  CATA("cata-lookbehind", "^(\\w+\\s?)*(?<=x)$", "a", 28, "",
       "exponential loop before a lookbehind (#192)"),
  /* (*NO_START_OPT): the subjects have no 'b', and the start-of-match
     optimizations would reject them at once; the work #192 targets is the
     backtracking. */
  CATA("cata-atomic-possessive", "(*NO_START_OPT)(?>a|aa)*+b", "a", 2000,
       "x", "possessive loop of an atomic group, quadratic (#192)"),
  CATA("cata-atomic", "(*NO_START_OPT)(?>a|aa)*b", "a", 2000, "x",
       "loop of an atomic group, quadratic (#192)"),
  CATA("cata-atomic-nested", "(*NO_START_OPT)^(?:(?>a|aa)a?)*b", "a", 40,
       "x", "loop of an atomic group and an optional item, exponential "
       "(#192)"),
  /* BT-recurse (#1515): stacks as deep as the subject is long, where each
     native `GroupEnd` scans the whole stack (#1529). */
  /* (*NO_START_OPT): the subject has no '.', which the start-of-match
     optimizations would see at once. Every start runs to the subject's
     end, so the call is quadratic on every engine: 4K, not 64K. */
  CATA("recurse-deep-inline-word", "(*NO_START_OPT)(?:(\\w)|\\s)*(?1)\\.", "a", 4096, "",
       "a called group run inline in a repeat over a 4K word with no '.' "
       "(VM, #1515)"),
  CATA("recurse-deep-inline-a", "(?:(a)|b)*(?1)", "a", 65536, "",
       "a called group run inline in a repeat over 64K 'a' (VM, #1515)"),
  CATA("recurse-deep-parens", "\\((?:[^()]|(?R))*\\)", "(", 32768, "*)",
       "recursion 32K parentheses deep (VM, #1515)"),
};
#define NWORKLOADS (sizeof workloads / sizeof workloads[0])

#define SHORT_CALLS 1000000L
#define COMPILE_GENERATED 1000
#define PARTIAL_CHUNK 1000

/* -------------------------------------------------------------- options */

static const char *opt_lib;
static int opt_jit;
static size_t opt_size = 16u << 20;
static int opt_reps = 5;
static const char *opt_only;
static const char *opt_expect;
static int opt_perturb;
static const char **opt_corpus;
static size_t opt_ncorpus;

static void fail(int status, const char *fmt, ...) {
  va_list ap;
  fputs("cg-pcre2-bench: ", stderr);
  va_start(ap, fmt);
  vfprintf(stderr, fmt, ap);
  va_end(ap);
  fputc('\n', stderr);
  exit(status);
}

static void *xmalloc(size_t n) {
  void *p = malloc(n ? n : 1);
  if (p == NULL) fail(2, "out of memory (%zu bytes)", n);
  return p;
}

static void *xrealloc(void *p, size_t n) {
  p = realloc(p, n ? n : 1);
  if (p == NULL) fail(2, "out of memory (%zu bytes)", n);
  return p;
}

/* --only: a comma-separated list of fnmatch globs. */
static int selected(const char *name) {
  if (opt_only == NULL) return 1;
  const char *p = opt_only;
  char glob[128];
  while (*p) {
    size_t n = strcspn(p, ",");
    if (n > 0 && n < sizeof glob) {
      memcpy(glob, p, n);
      glob[n] = 0;
      if (fnmatch(glob, name, 0) == 0) return 1;
    }
    p += n;
    if (*p == ',') p++;
  }
  return 0;
}

static size_t parse_size(const char *s) {
  char *end;
  unsigned long long v = strtoull(s, &end, 10);
  unsigned long long mul = 1;
  if (*end == 'K' || *end == 'k') mul = 1ull << 10, end++;
  else if (*end == 'M' || *end == 'm') mul = 1ull << 20, end++;
  else if (*end == 'G' || *end == 'g') mul = 1ull << 30, end++;
  if (end == s || *end != 0 || v == 0 || v > (1ull << 32) / mul)
    fail(1, "bad --size '%s' (bytes, or with K, M or G; at most 4G)", s);
  return (size_t)(v * mul);
}

/* ------------------------------------------------------------ the texts */

/* xorshift64*, fixed seed: the texts are the same on every run. */
static uint64_t rng_state;
static void rng_seed(uint64_t s) { rng_state = s; }
static uint32_t rnd(uint32_t n) {
  rng_state ^= rng_state >> 12;
  rng_state ^= rng_state << 25;
  rng_state ^= rng_state >> 27;
  return (uint32_t)((rng_state * 0x2545F4914F6CDD1DULL) >> 32) % n;
}

static const char *const words[] = {
  "the", "of", "and", "to", "a", "in", "that", "was", "he", "his", "it",
  "with", "is", "for", "as", "had", "you", "not", "be", "her", "on", "at",
  "by", "which", "have", "or", "from", "this", "him", "but", "all", "she",
  "they", "were", "my", "are", "me", "one", "their", "so", "an", "said",
  "them", "we", "who", "would", "been", "will", "no", "when", "there", "if",
  "more", "out", "up", "into", "do", "any", "your", "what", "has", "man",
  "could", "other", "than", "our", "some", "very", "time", "upon", "about",
  "may", "its", "only", "now", "like", "little", "then", "can", "should",
  "made", "did", "us", "such", "great", "before", "must", "two", "these",
  "see", "know", "over", "much", "down", "after", "first", "good", "men",
  "own", "never", "most", "old", "shall", "day", "where", "those", "came",
  "come", "himself", "way", "work", "life", "without", "go", "make", "well",
  "through", "being", "long", "say", "might", "how", "am", "too", "even",
  "again", "many", "back", "here", "think", "every", "people", "went",
  "same", "last", "thought", "away", "under", "take", "found", "hand",
  "eyes", "still", "place", "while", "just", "also", "young", "yet",
  "though", "against", "things", "get", "ever", "give", "house", "nothing",
  "morning", "evening", "something", "looking", "asking", "thinking",
  "going", "coming", "speaking", "sitting", "standing", "walking",
  "waiting", "during", "everything", "nevertheless", "notwithstanding",
  "circumstances", "extraordinary", "investigation", "correspondence",
  "communication", "understanding", "approximately", "consideration",
  "Baker", "Street", "London", "Lestrade", "Mycroft", "Moriarty", "Hudson",
  "Irene", "Adler", "Holmes", "Sherlock", "doctor", "inspector", "x2",
};
#define NWORDS (sizeof words / sizeof words[0])

static const char *const hosts[] = { "example", "gmail", "baker" };
static const char *const tlds[] = { "com", "org", "co.uk" };

struct buf {
  char *p;
  size_t len, cap;
};

static void put(struct buf *b, const char *s, size_t n) {
  if (b->len + n > b->cap) {
    while (b->len + n > b->cap) b->cap = b->cap ? b->cap * 2 : 4096;
    b->p = xrealloc(b->p, b->cap);
  }
  memcpy(b->p + b->len, s, n);
  b->len += n;
}
static void puts_(struct buf *b, const char *s) { put(b, s, strlen(s)); }
static void putc_(struct buf *b, char c) { put(b, &c, 1); }

/* A common word, skewed toward the start of the list. */
static const char *word(void) {
  uint32_t a = rnd(NWORDS), b = rnd(NWORDS);
  return words[a < b ? a : b];
}

static void digits(struct buf *b, int n) {
  for (int i = 0; i < n; i++) putc_(b, (char)('0' + rnd(10)));
}

/* One token of the English-like text: mostly words, sometimes the items
   the workloads look for. */
static void ascii_token(struct buf *b) {
  uint32_t r = rnd(1000);
  const char *w;
  if (r < 5) {
    puts_(b, "Sherlock Holmes");
  } else if (r < 10) {
    puts_(b, r < 8 ? "Watson" : r < 9 ? "watson" : "WATSON");
  } else if (r < 13) {
    puts_(b, word());
    putc_(b, '@');
    puts_(b, hosts[rnd(3)]);
    putc_(b, '.');
    puts_(b, tlds[rnd(3)]);
  } else if (r < 15) {
    digits(b, 4), putc_(b, '-'), digits(b, 2), putc_(b, '-'), digits(b, 2);
  } else if (r < 17) {
    w = word();
    puts_(b, w), putc_(b, ' '), puts_(b, w);
  } else if (r < 19) {
    puts_(b, r < 18 ? "foo" : rnd(2) ? "bar" : "baz");
    puts_(b, word());
    putc_(b, '.');
  } else if (r < 20) {
    puts_(b, rnd(2) ? "holmes and Holmes" : "Watson said to watson");
  } else if (r < 22) {
    digits(b, 1 + (int)rnd(6));
  } else {
    puts_(b, word());
    if (rnd(12) == 0) putc_(b, rnd(3) ? '.' : ',');
  }
}

static char *gen_ascii(size_t size) {
  struct buf b = { 0 };
  rng_seed(0x9E3779B97F4A7C15ULL);
  while (b.len < size) {
    int n = 6 + (int)rnd(10);
    for (int i = 0; i < n; i++) {
      if (i > 0) putc_(&b, ' ');
      if (i == 0 && rnd(8) == 0) puts_(&b, "the");
      else if (i == n - 1 && rnd(8) == 0) puts_(&b, "of");
      else ascii_token(&b);
    }
    putc_(&b, '\n');
  }
  b.len = size;
  return b.p;
}

/* UTF-8 text: Cyrillic, Greek, accented Latin, CJK and ASCII words. */
static const char *const uwords[] = {
  "\xd0\xb8", /* и */
  "\xd0\xb2", /* в */
  "\xd0\xbd\xd0\xb5", /* не */
  "\xd0\xbe\xd0\xbd", /* он */
  "\xd1\x81\xd0\xba\xd0\xb0\xd0\xb7\xd0\xb0\xd0\xbb", /* сказал */
  "\xd0\xb4\xd0\xbe\xd0\xba\xd1\x82\xd0\xbe\xd1\x80", /* доктор */
  "\xd1\x83\xd0\xbb\xd0\xb8\xd1\x86\xd0\xb0", /* улица */
  "\xd0\x9b\xd0\xbe\xd0\xbd\xd0\xb4\xd0\xbe\xd0\xbd", /* Лондон */
  "\xd0\xa8\xd0\xb5\xd1\x80\xd0\xbb\xd0\xbe\xd0\xba", /* Шерлок */
  "\xd0\xa5\xd0\xbe\xd0\xbb\xd0\xbc\xd1\x81", /* Холмс */
  "\xd0\x91\xd0\xb5\xd0\xb9\xd0\xba\xd0\xb5\xd1\x80", /* Бейкер */
  "\xd0\xa1\xd1\x82\xd1\x80\xd0\xb8\xd1\x82", /* Стрит */
  "\xd0\x9c\xd0\xbe\xd1\x80\xd0\xb8\xd0\xb0\xd1\x80\xd1\x82\xd0\xb8", /* Мориарти */
  "\xce\x95\xce\xbb\xce\xbb\xce\xac\xce\xb4\xce\xb1", /* Ελλάδα */
  "\xce\xbb\xcf\x8c\xce\xb3\xce\xbf\xcf\x82", /* λόγος */
  "caf\xc3\xa9", "na\xc3\xafve", "\xc3\xbc" "ber", "Stra\xc3\x9f" "e",
  "\xc3\x89" "cole", "\xe6\x97\xa5\xe6\x9c\xac\xe8\xaa\x9e", /* 日本語 */
  "\xe5\x80\xab\xe6\x95\xa6", /* 倫敦 */
  "the", "of", "and", "street", "London",
};
#define NUWORDS (sizeof uwords / sizeof uwords[0])

static char *gen_utf8(size_t size) {
  struct buf b = { 0 };
  rng_seed(0xD1B54A32D192ED03ULL);
  while (b.len < size) {
    int n = 5 + (int)rnd(8);
    for (int i = 0; i < n; i++) {
      if (i > 0) putc_(&b, ' ');
      uint32_t r = rnd(1u << 16);
      if (r == 0) puts_(&b, "\xd0\x94\xd0\xbe\xd0\xba\xd1\x82\xd0\xbe\xd1\x80 " WATSON);
      else if (r < 32) puts_(&b, "\xd0\xb8 " WATSON); /* и Ватсон: no match */
      else puts_(&b, uwords[rnd(NUWORDS)]);
    }
    putc_(&b, '\n');
  }
  /* End on a character boundary, so the text is valid UTF-8. */
  size_t len = size;
  while (len > 0 && ((unsigned char)b.p[len] & 0xC0) == 0x80) len--;
  memset(b.p + len, ' ', size - len);
  b.len = size;
  return b.p;
}

/* The UTF-8 text with an invalid sequence at about one byte in 2K: a
   stray continuation byte, a byte never in UTF-8, a truncated character,
   an overlong encoding or a surrogate. */
static char *gen_utf8_bad(const char *good, size_t size) {
  static const char *const bad[] = {
    "\x80", "\xff", "\xe2\x82", "\xc0\xaf", "\xed\xa0\x80",
  };
  char *s = xmalloc(size);
  memcpy(s, good, size);
  rng_seed(0x94D049BB133111EBULL);
  for (size_t i = 0; i < size / 2048; i++) {
    const char *b = bad[rnd(sizeof bad / sizeof *bad)];
    size_t n = strlen(b);
    if (size <= n) break;
    memcpy(s + rnd((uint32_t)(size - n)), b, n);
  }
  return s;
}

/* ----------------------------------------------------------- the engine */

static pcre2_match_context *mctx;
static pcre2_jit_stack *jit_stack;

static double now(void) {
  struct timespec t;
  clock_gettime(CLOCK_MONOTONIC, &t);
  return (double)t.tv_sec + (double)t.tv_nsec * 1e-9;
}

static int cmp_double(const void *a, const void *b) {
  double x = *(const double *)a, y = *(const double *)b;
  return x < y ? -1 : x > y;
}

static double median(double *v, int n) {
  qsort(v, (size_t)n, sizeof *v, cmp_double);
  return n % 2 ? v[n / 2] : (v[n / 2 - 1] + v[n / 2]) / 2;
}

static const char *errtext(int rc) {
  static char msg[256];
  if (pcre2_get_error_message(rc, (PCRE2_UCHAR *)msg, sizeof msg) < 0)
    snprintf(msg, sizeof msg, "error %d", rc);
  return msg;
}

struct compiled {
  pcre2_code *code;
  int jit; /* pcre2_jit_compile succeeded: match with pcre2_jit_match */
};

/* jit_extra: JIT modes besides PCRE2_JIT_COMPLETE. */
static struct compiled compile(const char *pat, size_t len, uint32_t options,
                               pcre2_compile_context *cctx, int *err,
                               uint32_t jit_extra) {
  struct compiled c = { NULL, 0 };
  PCRE2_SIZE off;
  c.code = pcre2_compile((PCRE2_SPTR)pat, len, options, err, &off, cctx);
  if (c.code != NULL && opt_jit)
    c.jit = pcre2_jit_compile(c.code, PCRE2_JIT_COMPLETE | jit_extra) == 0;
  return c;
}

static int match(const struct compiled *c, const char *s, size_t len,
                 size_t off, uint32_t options, pcre2_match_data *md) {
  if (c->jit)
    return pcre2_jit_match(c->code, (PCRE2_SPTR)s, len, off, options, md,
                           mctx);
  return pcre2_match(c->code, (PCRE2_SPTR)s, len, off, options, md, mctx);
}

static struct compiled must_compile(const struct workload *w) {
  int err;
  uint32_t jit_extra = 0;
  if (w->kind == K_PARTIAL)
    jit_extra = (uint32_t)w->repeat == PCRE2_PARTIAL_HARD
                    ? PCRE2_JIT_PARTIAL_HARD
                    : PCRE2_JIT_PARTIAL_SOFT;
  struct compiled c = compile(w->pattern, PCRE2_ZERO_TERMINATED, w->options,
                              NULL, &err, jit_extra);
  if (c.code == NULL)
    fail(2, "%s: pattern does not compile: %s", w->name, errtext(err));
  return c;
}

/* Every match from the start of the text on, each search starting where
   the previous match ended (one character on after an empty match).
   Returns the count, or exits on an error. */
static long scan(const struct workload *w, const struct compiled *c,
                 pcre2_match_data *md, const char *s, size_t len) {
  int utf = (w->options & PCRE2_UTF) != 0;
  uint32_t options = 0;
  size_t off = 0;
  long n = 0;
  while (off <= len) {
    int rc;
    if (w->kind == K_DFA) {
      int ws[1000];
      rc = pcre2_dfa_match(c->code, (PCRE2_SPTR)s, len, off, options, md,
                           mctx, ws, sizeof ws / sizeof ws[0]);
    } else {
      rc = match(c, s, len, off, options, md);
    }
    if (rc == PCRE2_ERROR_NOMATCH) break;
    /* rc 0: the ovector is too small (W_OVEC1, or many DFA matches), but
       there was a match. */
    if (rc < 0) fail(2, "%s: match at offset %zu: %s", w->name, off, errtext(rc));
    PCRE2_SIZE *ov = pcre2_get_ovector_pointer(md);
    size_t end = ov[1];
    n++;
    if (end <= off || ov[1] == ov[0]) {
      end = (end > off ? end : off) + 1;
      while (utf && end < len && ((unsigned char)s[end] & 0xC0) == 0x80) end++;
    }
    off = end;
    if (w->flags & W_NOCHECK || (w->flags & W_JIT_WALK && !c->jit))
      options = PCRE2_NO_UTF_CHECK;
  }
  return n;
}

static char *build_subject(const struct workload *w, size_t *len) {
  /* A suffix that starts with "*" is the rest repeated `repeat` times
     too: "(" then "*)" nests that many parentheses. */
  const char *sfx_unit = w->suffix;
  int sfx_rep = 1;
  if (sfx_unit[0] == '*') sfx_unit++, sfx_rep = w->repeat;
  size_t u = strlen(w->unit), sfx = strlen(sfx_unit);
  *len = u * (size_t)w->repeat + sfx * (size_t)sfx_rep;
  char *s = xmalloc(*len + 1);
  for (int i = 0; i < w->repeat; i++) memcpy(s + u * (size_t)i, w->unit, u);
  for (int i = 0; i < sfx_rep; i++)
    memcpy(s + u * (size_t)w->repeat + sfx * (size_t)i, sfx_unit, sfx);
  s[*len] = 0;
  return s;
}

/* --------------------------------------------------------- the corpus */

struct pattern {
  char *text;
  size_t len;
  uint32_t options, extra;
};

static struct pattern *corpus;
static size_t ncorpus, corpus_cap;

struct flagname {
  const char *name;
  uint32_t options, extra;
};

/* The pcre2test modifiers that set compile options. Others are ignored,
   except those listed in skip_modifiers, whose patterns are not used. */
static const struct flagname flagnames[] = {
  { "caseless", PCRE2_CASELESS, 0 },
  { "multiline", PCRE2_MULTILINE, 0 },
  { "dotall", PCRE2_DOTALL, 0 },
  { "extended", PCRE2_EXTENDED, 0 },
  { "extended_more", PCRE2_EXTENDED_MORE, 0 },
  { "no_auto_capture", PCRE2_NO_AUTO_CAPTURE, 0 },
  { "dupnames", PCRE2_DUPNAMES, 0 },
  { "ungreedy", PCRE2_UNGREEDY, 0 },
  { "utf", PCRE2_UTF, 0 },
  { "ucp", PCRE2_UCP, 0 },
  { "allow_empty_class", PCRE2_ALLOW_EMPTY_CLASS, 0 },
  { "alt_bsux", PCRE2_ALT_BSUX, 0 },
  { "alt_circumflex", PCRE2_ALT_CIRCUMFLEX, 0 },
  { "alt_verbnames", PCRE2_ALT_VERBNAMES, 0 },
  { "alt_extended_class", PCRE2_ALT_EXTENDED_CLASS, 0 },
  { "auto_callout", PCRE2_AUTO_CALLOUT, 0 },
  { "dollar_endonly", PCRE2_DOLLAR_ENDONLY, 0 },
  { "firstline", PCRE2_FIRSTLINE, 0 },
  { "literal", PCRE2_LITERAL, 0 },
  { "match_unset_backref", PCRE2_MATCH_UNSET_BACKREF, 0 },
  { "never_backslash_c", PCRE2_NEVER_BACKSLASH_C, 0 },
  { "never_utf", PCRE2_NEVER_UTF, 0 },
  { "no_auto_possess", PCRE2_NO_AUTO_POSSESS, 0 },
  { "no_dotstar_anchor", PCRE2_NO_DOTSTAR_ANCHOR, 0 },
  { "no_start_optimize", PCRE2_NO_START_OPTIMIZE, 0 },
  { "anchored", PCRE2_ANCHORED, 0 },
  { "endanchored", PCRE2_ENDANCHORED, 0 },
  { "allow_lookaround_bsk", 0, PCRE2_EXTRA_ALLOW_LOOKAROUND_BSK },
  { "bad_escape_is_literal", 0, PCRE2_EXTRA_BAD_ESCAPE_IS_LITERAL },
  { "match_line", 0, PCRE2_EXTRA_MATCH_LINE },
  { "match_word", 0, PCRE2_EXTRA_MATCH_WORD },
  { "escaped_cr_is_lf", 0, PCRE2_EXTRA_ESCAPED_CR_IS_LF },
  { "extra_alt_bsux", 0, PCRE2_EXTRA_ALT_BSUX },
  { "python_octal", 0, PCRE2_EXTRA_PYTHON_OCTAL },
};

static const char *const skip_modifiers[] = {
  "hex", "expand", "posix", "posix_nosub", "push", "pushcopy",
  "pushtablescopy", "convert", "null_pattern",
};

/* Apply one comma-separated modifier; 0 if the pattern is to be skipped. */
static int modifier(const char *m, size_t n, struct pattern *p) {
  char name[64];
  while (n > 0 && (*m == ' ' || *m == '\t')) m++, n--;
  while (n > 0 && (m[n - 1] == ' ' || m[n - 1] == '\t' || m[n - 1] == '\r'))
    n--;
  if (n == 0 || n >= sizeof name) return 1;
  memcpy(name, m, n);
  name[n] = 0;
  char *eq = strchr(name, '=');
  if (eq != NULL) *eq = 0;
  for (size_t i = 0; i < sizeof skip_modifiers / sizeof *skip_modifiers; i++)
    if (strcmp(name, skip_modifiers[i]) == 0) return 0;
  for (size_t i = 0; i < sizeof flagnames / sizeof *flagnames; i++)
    if (strcmp(name, flagnames[i].name) == 0) {
      p->options |= flagnames[i].options;
      p->extra |= flagnames[i].extra;
      return 1;
    }
  /* Single-letter modifiers, run together ("Ix", "imsx", "xx"). */
  if (eq == NULL && strspn(name, "BIgimnsx") == n) {
    int x = 0;
    for (size_t i = 0; i < n; i++) switch (name[i]) {
        case 'i': p->options |= PCRE2_CASELESS; break;
        case 'm': p->options |= PCRE2_MULTILINE; break;
        case 's': p->options |= PCRE2_DOTALL; break;
        case 'n': p->options |= PCRE2_NO_AUTO_CAPTURE; break;
        case 'x': x++; break;
      }
    if (x == 1) p->options |= PCRE2_EXTENDED;
    if (x > 1) p->options |= PCRE2_EXTENDED_MORE;
  }
  return 1;
}

/* Read the patterns of a pcre2test input file: after a blank line (or at
   the start), a line that is not a `#` comment or command starts a
   pattern, delimited by its first character and possibly continued over
   several lines, with comma-separated modifiers after the closing
   delimiter; the lines up to the next blank line are subjects. */
static size_t read_corpus(const char *file) {
  FILE *f = fopen(file, "rb");
  if (f == NULL) fail(2, "cannot open --corpus %s", file);
  char *line = NULL;
  size_t cap = 0, before = ncorpus;
  ssize_t got;
  int in_data = 0;
  while ((got = getline(&line, &cap, f)) >= 0) {
    size_t i = 0, n = (size_t)got;
    while (i < n && (line[i] == ' ' || line[i] == '\t' || line[i] == '\r' ||
                     line[i] == '\n'))
      i++;
    if (i == n) { in_data = 0; continue; }
    if (in_data) continue;
    if (line[0] == '#') continue;
    char delim = line[i];
    if ((delim >= '0' && delim <= '9') || (delim >= 'a' && delim <= 'z') ||
        (delim >= 'A' && delim <= 'Z') || delim == '\\')
      continue;
    in_data = 1;
    struct buf pat = { 0 };
    put(&pat, line + i + 1, n - i - 1);
    size_t q = 0;
    for (;;) {
      while (q < pat.len) {
        if (pat.p[q] == '\\' && q + 1 < pat.len) q += 2;
        else if (pat.p[q] == delim) break;
        else q++;
      }
      if (q < pat.len) break;
      if ((got = getline(&line, &cap, f)) < 0) break; /* unterminated */
      put(&pat, line, (size_t)got);
    }
    if (q >= pat.len) { free(pat.p); break; }
    struct pattern p = { NULL, q, 0, 0 };
    const char *m = pat.p + q + 1, *end = pat.p + pat.len;
    int keep = 1;
    while (keep && m < end) {
      size_t k = 0;
      while (m + k < end && m[k] != ',' && m[k] != '\n') k++;
      keep = modifier(m, k, &p);
      if (m + k >= end || m[k] == '\n') break;
      m += k + 1;
    }
    if (!keep) { free(pat.p); continue; }
    p.text = xmalloc(q + 1);
    memcpy(p.text, pat.p, q);
    p.text[q] = 0;
    free(pat.p);
    if (ncorpus == corpus_cap) {
      corpus_cap = corpus_cap ? corpus_cap * 2 : 1024;
      corpus = xrealloc(corpus, corpus_cap * sizeof *corpus);
    }
    corpus[ncorpus++] = p;
  }
  free(line);
  fclose(f);
  return ncorpus - before;
}

/* ------------------------------------------------------------ reporting */

static const char *mode_name(void) { return opt_jit ? "jit" : "interp"; }

static void report(const char *name, double value, const char *unit,
                   const char *count) {
  printf("%s\t%s\t%s\t%.6g\t%s\t%s\n", opt_lib, mode_name(), name, value,
         unit, count);
  fflush(stdout);
}

static void report_count(const char *name, double value, const char *unit,
                         long count) {
  char c[32];
  if (opt_perturb) count++, opt_perturb = 0;
  snprintf(c, sizeof c, "%ld", count);
  report(name, value, unit, c);
}

static void check_count(const struct workload *w, const char *what,
                        long want, long got) {
  if (want != got)
    fail(2, "%s%s: count %ld on a timed run, %ld on the warm-up", w->name,
         what, got, want);
}

/* ------------------------------------------------------------ workloads */

static char *ascii_text, *utf8_text, *utf8_bad_text;

static const char *text_for(const struct workload *w) {
  if (w->text == T_UTF8_BAD) {
    if (utf8_text == NULL) utf8_text = gen_utf8(opt_size);
    if (utf8_bad_text == NULL)
      utf8_bad_text = gen_utf8_bad(utf8_text, opt_size);
    return utf8_bad_text;
  }
  if (w->text == T_UTF8) {
    if (utf8_text == NULL) utf8_text = gen_utf8(opt_size);
    return utf8_text;
  }
  if (ascii_text == NULL) ascii_text = gen_ascii(opt_size);
  return ascii_text;
}

/* W_CALLOUT: the callout's calls and the sum of its numbers. */
static long callout_calls, callout_sum;

static int on_callout(pcre2_callout_block *cb, void *data) {
  (void)data;
  callout_calls++;
  callout_sum += (long)cb->callout_number;
  return 0;
}

static void run_scan(const struct workload *w, double *t) {
  const char *s = text_for(w);
  struct compiled c = must_compile(w);
  if (w->flags & W_CALLOUT) pcre2_set_callout(mctx, on_callout, NULL);
  callout_calls = callout_sum = 0;
  pcre2_match_data *md = w->kind == K_DFA ? pcre2_match_data_create(32, NULL)
                         : w->flags & W_OVEC1
                             ? pcre2_match_data_create(1, NULL)
                             : pcre2_match_data_create_from_pattern(c.code, NULL);
  if (md == NULL) fail(2, "%s: no match data", w->name);
  long count = scan(w, &c, md, s, opt_size);
  for (int r = 0; r < opt_reps; r++) {
    double t0 = now();
    long n = scan(w, &c, md, s, opt_size);
    t[r] = now() - t0;
    check_count(w, "", count, n);
  }
  /* The count is the matches only: where a callout runs, and how often,
     may differ between the interpreter and the JIT. */
  if (w->flags & W_CALLOUT) {
    pcre2_set_callout(mctx, NULL, NULL);
    if (callout_calls == 0) fail(2, "%s: the callout never ran", w->name);
    fprintf(stderr, "cg-pcre2-bench: %s: %ld callouts per run, numbers "
            "summing to %ld\n", w->name, callout_calls / (opt_reps + 1),
            callout_sum / (opt_reps + 1));
  }
  double sec = median(t, opt_reps);
  report_count(w->name, sec > 0 ? (double)opt_size / (1 << 20) / sec : 0,
               "MB/s", count);
  pcre2_match_data_free(md);
  pcre2_code_free(c.code);
}

/* K_PARTIAL: every match over the text as if it came in PARTIAL_CHUNK-byte
   chunks. Each search runs to the end of the chunks seen so far; on a
   partial match (PCRE2_ERROR_PARTIAL) the next search waits for the next
   chunk and starts at the partial match's start, as a streaming caller
   does. The count is the complete matches in the high bits and the
   partial results in the low ones. */
static long partial_scan(const struct workload *w, const struct compiled *c,
                         pcre2_match_data *md, const char *s, size_t len) {
  uint32_t options = (uint32_t)w->repeat;
  size_t off = 0, end = len < PARTIAL_CHUNK ? len : PARTIAL_CHUNK;
  long complete = 0, partial = 0;
  for (;;) {
    int rc = off <= end ? match(c, s, end, off, options, md)
                        : PCRE2_ERROR_NOMATCH;
    PCRE2_SIZE *ov = pcre2_get_ovector_pointer(md);
    if (rc == PCRE2_ERROR_NOMATCH || rc == PCRE2_ERROR_PARTIAL) {
      if (rc == PCRE2_ERROR_PARTIAL) {
        partial++;
        if (ov[0] > off) off = ov[0];
      } else if (off < end) {
        off = end;
      }
      if (end == len) break;
      end = len - end < PARTIAL_CHUNK ? len : end + PARTIAL_CHUNK;
      continue;
    }
    if (rc < 0) fail(2, "%s: match at offset %zu: %s", w->name, off, errtext(rc));
    complete++;
    off = ov[1] > ov[0] && ov[1] > off ? ov[1] : off + 1;
  }
  return complete * 4294967296L + partial;
}

static void run_partial(const struct workload *w, double *t) {
  const char *s = text_for(w);
  struct compiled c = must_compile(w);
  pcre2_match_data *md = pcre2_match_data_create_from_pattern(c.code, NULL);
  if (md == NULL) fail(2, "%s: no match data", w->name);
  long count = partial_scan(w, &c, md, s, opt_size);
  if (count % 4294967296L == 0)
    fail(2, "%s: no partial match: no chunk ends mid-match", w->name);
  for (int r = 0; r < opt_reps; r++) {
    double t0 = now();
    long n = partial_scan(w, &c, md, s, opt_size);
    t[r] = now() - t0;
    check_count(w, "", count, n);
  }
  double sec = median(t, opt_reps);
  report_count(w->name, sec > 0 ? (double)opt_size / (1 << 20) / sec : 0,
               "MB/s", count);
  pcre2_match_data_free(md);
  pcre2_code_free(c.code);
}

/* K_SUBST: pcre2_substitute with PCRE2_SUBSTITUTE_GLOBAL over the text, into
   a buffer with room for the result. The count is the substitutions made in
   the high bits and a 32-bit FNV-1a hash of the output in the low ones, so
   the libraries must agree on the result as well as on the matches. */
static long subst_count(int rc, const PCRE2_UCHAR *out, PCRE2_SIZE len) {
  uint32_t h = 2166136261u;
  for (PCRE2_SIZE i = 0; i < len; i++) h = (h ^ out[i]) * 16777619u;
  return (long)rc * 4294967296L + (long)h;
}

/* W_SUB_CALLOUT, W_SUB_SKIP: the callout's calls, and a hash of what it
   was shown (the substitution's number, the output offsets and the match),
   folded into the count. */
static long sub_calls;
static uint32_t sub_hash;

static void sub_fold(PCRE2_SIZE v) {
  for (int i = 0; i < 8; i++, v >>= 8)
    sub_hash = (sub_hash ^ (uint32_t)(v & 0xff)) * 16777619u;
}

/* data is non-NULL for W_SUB_SKIP. */
static int on_sub_callout(pcre2_substitute_callout_block *cb, void *data) {
  sub_calls++;
  sub_fold(cb->subscount);
  sub_fold(cb->output_offsets[0]);
  sub_fold(cb->output_offsets[1]);
  sub_fold(cb->ovector[0]);
  sub_fold(cb->ovector[1]);
  return data != NULL && cb->subscount % 3 == 0;
}

static void run_subst(const struct workload *w, double *t) {
  const char *s = text_for(w);
  struct compiled c = must_compile(w);
  static int skip;
  int sub_callout = (w->flags & (W_SUB_CALLOUT | W_SUB_SKIP)) != 0;
  if (sub_callout)
    pcre2_set_substitute_callout(mctx, on_sub_callout,
                                 w->flags & W_SUB_SKIP ? &skip : NULL);
  pcre2_match_data *md = pcre2_match_data_create_from_pattern(c.code, NULL);
  if (md == NULL) fail(2, "%s: no match data", w->name);
  size_t cap = 4 * opt_size + 4096;
  PCRE2_UCHAR *out = malloc(cap);
  if (out == NULL) fail(2, "%s: no output buffer", w->name);
  uint32_t options = PCRE2_SUBSTITUTE_GLOBAL | (uint32_t)w->repeat;
  long count = -1;
  for (int r = -1; r < opt_reps; r++) {
    PCRE2_SIZE outlen = cap;
    sub_calls = 0;
    sub_hash = 2166136261u;
    double t0 = now();
    int rc = pcre2_substitute(c.code, (PCRE2_SPTR)s, opt_size, 0, options, md,
                              mctx, (PCRE2_SPTR)w->unit, PCRE2_ZERO_TERMINATED,
                              out, &outlen);
    double dt = now() - t0;
    if (rc < 0) fail(2, "%s: %s", w->name, errtext(rc));
    long n = subst_count(rc, out, outlen);
    if (sub_callout) {
      if (sub_calls == 0 || sub_calls < rc)
        fail(2, "%s: %ld substitute callouts for %d substitutions", w->name,
             sub_calls, rc);
      n ^= (long)sub_hash;
    }
    if (r < 0) count = n;
    else t[r] = dt, check_count(w, "", count, n);
  }
  pcre2_set_substitute_callout(mctx, NULL, NULL);
  double sec = median(t, opt_reps);
  report_count(w->name, sec > 0 ? (double)opt_size / (1 << 20) / sec : 0,
               "MB/s", count);
  free(out);
  pcre2_match_data_free(md);
  pcre2_code_free(c.code);
}

static void run_calls(const struct workload *w, double *t) {
  size_t len;
  char *s = build_subject(w, &len);
  struct compiled c[2];
  pcre2_match_data *md[2];
  int npat = w->pattern2 != NULL ? 2 : 1;
  c[0] = must_compile(w);
  c[1] = c[0];
  if (npat == 2) {
    int err;
    c[1] = compile(w->pattern2, PCRE2_ZERO_TERMINATED, w->options, NULL, &err,
                   0);
    if (c[1].code == NULL)
      fail(2, "%s: pattern2 does not compile: %s", w->name, errtext(err));
  }
  /* Two patterns: room for both patterns' groups, as PHP's and nginx's
     shared match data has. */
  md[0] = npat == 1 ? pcre2_match_data_create_from_pattern(c[0].code, NULL)
                    : pcre2_match_data_create(16, NULL);
  md[1] = (w->flags & W_OWN_MD) ? pcre2_match_data_create(16, NULL) : md[0];
  if (md[0] == NULL || md[1] == NULL) fail(2, "%s: no match data", w->name);
  long count = -1;
  for (int r = -1; r < opt_reps; r++) {
    long n = 0;
    double t0 = now();
    for (long i = 0; i < SHORT_CALLS; i++) {
      int k = (int)(i % npat);
      int rc = match(&c[k], s, len, 0, 0, md[k]);
      if (rc >= 0) n++;
      else if (rc != PCRE2_ERROR_NOMATCH)
        fail(2, "%s: %s", w->name, errtext(rc));
    }
    double dt = now() - t0;
    if (r < 0) count = n;
    else t[r] = dt, check_count(w, "", count, n);
  }
  report_count(w->name, median(t, opt_reps) / SHORT_CALLS * 1e9, "ns", count);
  if (md[1] != md[0]) pcre2_match_data_free(md[1]);
  pcre2_match_data_free(md[0]);
  if (npat == 2) pcre2_code_free(c[1].code);
  pcre2_code_free(c[0].code);
  free(s);
}

/* One call per run: K_BACKTRACK (the count is 0 or 1 and must agree) and
   K_CATA (the count is the return code, which may differ). */
static void run_one(const struct workload *w, double *t) {
  size_t len;
  char *s = build_subject(w, &len);
  struct compiled c = must_compile(w);
  pcre2_match_data *md = pcre2_match_data_create_from_pattern(c.code, NULL);
  if (md == NULL) fail(2, "%s: no match data", w->name);
  int first = 0;
  for (int r = -1; r < opt_reps; r++) {
    double t0 = now();
    int rc = match(&c, s, len, 0, 0, md);
    double dt = now() - t0;
    if (r < 0) first = rc;
    else t[r] = dt;
    if (rc != first)
      fail(2, "%s: return code %d on a timed run, %d on the warm-up", w->name,
           rc, first);
  }
  double ms = median(t, opt_reps) * 1e3;
  if (w->kind == K_CATA) {
    char rc[32];
    snprintf(rc, sizeof rc, "rc=%d", first);
    report(w->name, ms, "ms", rc);
  } else {
    if (first < 0 && first != PCRE2_ERROR_NOMATCH)
      fail(2, "%s: %s", w->name, errtext(first));
    report_count(w->name, ms, "ms", first >= 0);
  }
  pcre2_match_data_free(md);
  pcre2_code_free(c.code);
  free(s);
}

static void run_compile(const struct workload *w, double *t) {
  char pat[256];
  long count = -1;
  for (int r = -1; r < opt_reps; r++) {
    long n = 0;
    double t0 = now();
    for (int i = 0; i < COMPILE_GENERATED; i++) {
      int len = snprintf(pat, sizeof pat, w->pattern, i, i);
      int err;
      struct compiled c = compile(pat, (size_t)len, w->options, NULL, &err, 0);
      if (c.code != NULL) n++, pcre2_code_free(c.code);
    }
    double dt = now() - t0;
    if (r < 0) count = n;
    else t[r] = dt, check_count(w, "", count, n);
  }
  if (count != COMPILE_GENERATED)
    fail(2, "%s: %ld of %d patterns compiled", w->name, count,
         COMPILE_GENERATED);
  report_count(w->name, median(t, opt_reps) / COMPILE_GENERATED * 1e6, "us",
               count);
}

/* One pass over corpus[from, to): compile the patterns (only those marked
   in ok, if ok[] is filled) and count those that compiled. */
static long corpus_pass(size_t from, size_t to, pcre2_compile_context *cctx,
                        unsigned char *ok, int mark) {
  long n = 0;
  for (size_t i = from; i < to; i++) {
    if (!mark && !ok[i - from]) continue;
    const struct pattern *p = &corpus[i];
    pcre2_set_compile_extra_options(cctx, p->extra);
    int err;
    struct compiled c = compile(p->text, p->len, p->options, cctx, &err, 0);
    if (c.code != NULL) {
      n++;
      pcre2_code_free(c.code);
    }
    if (mark) ok[i - from] = c.code != NULL;
  }
  return n;
}

static int run_corpus(const struct workload *w, double *t) {
  int reported = 0;
  pcre2_compile_context *cctx = pcre2_compile_context_create(NULL);
  if (cctx == NULL) fail(2, "no compile context");
  size_t from = 0;
  for (size_t f = 0; f < opt_ncorpus; f++) {
    size_t to = from + read_corpus(opt_corpus[f]);
    const char *base = strrchr(opt_corpus[f], '/');
    base = base ? base + 1 : opt_corpus[f];
    char name[128];
    snprintf(name, sizeof name, "compile-%s", base);
    if (!selected(name) && !selected(w->name)) { from = to; continue; }
    unsigned char *ok = xmalloc(to - from);
    long count = corpus_pass(from, to, cctx, ok, 1);
    for (int r = 0; r < opt_reps; r++) {
      double t0 = now();
      long n = corpus_pass(from, to, cctx, ok, 0);
      t[r] = now() - t0;
      check_count(w, base, count, n);
    }
    fprintf(stderr, "cg-pcre2-bench: %s: %ld of %zu patterns compile\n", name,
            count, to - from);
    report_count(name, count ? median(t, opt_reps) / (double)count * 1e6 : 0,
                 "us", count);
    free(ok);
    reported++;
    from = to;
  }
  pcre2_compile_context_free(cctx);
  return reported;
}

/* ------------------------------------------------------------------ main */

static void usage(void) {
  fputs("usage: cg-pcre2-bench --lib NAME [--mode interp|jit] [--size N[K|M|G]]\n"
        "         [--reps N] [--only GLOB[,GLOB...]] [--corpus FILE]...\n"
        "         [--expect pcre2|cg-pcre2] [--perturb]\n"
        "       cg-pcre2-bench --list | --version\n",
        stderr);
  exit(1);
}

static void library_version(char *v, size_t n, int *jit) {
  int len = pcre2_config(PCRE2_CONFIG_VERSION, NULL);
  if (len <= 0 || (size_t)len > n || pcre2_config(PCRE2_CONFIG_VERSION, v) < 0)
    snprintf(v, n, "unknown");
  if (pcre2_config(PCRE2_CONFIG_JIT, jit) < 0) *jit = 0;
}

int main(int argc, char **argv) {
  char version[256];
  int have_jit;
  library_version(version, sizeof version, &have_jit);
  for (int i = 1; i < argc; i++) {
    const char *a = argv[i];
    const char *v = i + 1 < argc ? argv[i + 1] : NULL;
    if (strcmp(a, "--list") == 0) {
      for (size_t k = 0; k < NWORKLOADS; k++)
        printf("%-26s %s\n", workloads[k].name, workloads[k].what);
      return 0;
    } else if (strcmp(a, "--version") == 0) {
      printf("%s\tjit=%d\n", version, have_jit);
      return 0;
    } else if (strcmp(a, "--perturb") == 0) {
      opt_perturb = 1;
    } else if (v == NULL) {
      usage();
    } else if (strcmp(a, "--lib") == 0) {
      opt_lib = v, i++;
    } else if (strcmp(a, "--mode") == 0) {
      if (strcmp(v, "jit") == 0) opt_jit = 1;
      else if (strcmp(v, "interp") != 0) usage();
      i++;
    } else if (strcmp(a, "--size") == 0) {
      opt_size = parse_size(v), i++;
    } else if (strcmp(a, "--reps") == 0) {
      opt_reps = atoi(v), i++;
      if (opt_reps < 1 || opt_reps > 1000) fail(1, "bad --reps '%s'", v);
    } else if (strcmp(a, "--only") == 0) {
      opt_only = v, i++;
    } else if (strcmp(a, "--expect") == 0) {
      opt_expect = v, i++;
    } else if (strcmp(a, "--corpus") == 0) {
      opt_corpus = xrealloc(opt_corpus, (opt_ncorpus + 1) * sizeof *opt_corpus);
      opt_corpus[opt_ncorpus++] = v, i++;
    } else {
      usage();
    }
  }
  if (opt_lib == NULL) usage();
  int is_cg_pcre2 = strstr(version, "(cg)") != NULL;
  if (opt_expect != NULL &&
      (strcmp(opt_expect, "cg-pcre2") == 0) != is_cg_pcre2)
    fail(2, "expected %s, but the loaded libpcre2-8 is '%s'", opt_expect,
         version);
  if (opt_jit && !have_jit) fail(2, "mode jit, but '%s' has no JIT", version);
  fprintf(stderr, "cg-pcre2-bench: %s %s: libpcre2-8 '%s'\n", opt_lib,
          mode_name(), version);

  mctx = pcre2_match_context_create(NULL);
  if (mctx == NULL) fail(2, "no match context");
  if (opt_jit) {
    jit_stack = pcre2_jit_stack_create(32 * 1024, 8 * 1024 * 1024, NULL);
    if (jit_stack == NULL) fail(2, "no JIT stack");
    pcre2_jit_stack_assign(mctx, NULL, jit_stack);
  }

  double *t = xmalloc((size_t)opt_reps * sizeof *t);
  /* matched counts the selected workloads, ran those this mode runs: a
     selection of interp-only workloads (dfa-*) runs nothing in mode jit,
     which is not an error. */
  int matched = 0, ran = 0;
  for (size_t k = 0; k < NWORKLOADS; k++) {
    const struct workload *w = &workloads[k];
    if (w->kind == K_CORPUS) {
      if (opt_ncorpus > 0) {
        int n = run_corpus(w, t);
        matched += n;
        ran += n;
      }
      continue;
    }
    if (!selected(w->name)) continue;
    matched++;
    if (w->kind == K_DFA && opt_jit) continue;
    fprintf(stderr, "cg-pcre2-bench: %s\n", w->name);
    switch (w->kind) {
      case K_SCAN:
      case K_DFA: run_scan(w, t); break;
      case K_SUBST: run_subst(w, t); break;
      case K_PARTIAL: run_partial(w, t); break;
      case K_CALLS: run_calls(w, t); break;
      case K_BACKTRACK:
      case K_CATA: run_one(w, t); break;
      case K_COMPILE: run_compile(w, t); break;
      case K_CORPUS: break;
    }
    ran++;
  }
  if (matched == 0) fail(1, "--only '%s' selects no workload", opt_only);
  if (ran == 0)
    fprintf(stderr,
            "cg-pcre2-bench: --only '%s': the selected workloads run in mode "
            "interp only\n",
            opt_only);
  free(t);
  if (jit_stack != NULL) pcre2_jit_stack_free(jit_stack);
  pcre2_match_context_free(mctx);
  free(ascii_text);
  free(utf8_text);
  free(utf8_bad_text);
  return 0;
}
