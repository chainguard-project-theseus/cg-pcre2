/* bench/consumers/glib/bench.c: GRegex over a generated log, the way GLib
 * programs call it. Built by glib.sh against Wolfi's libglib-2.0.
 *
 *   bench match         g_regex_match + g_match_info_next (G_REGEX_OPTIMIZE: JIT)
 *   bench replace       g_regex_replace with back-references (GLib's defaults)
 *   bench split-simple  g_regex_split_simple per line (compiles every call)
 *   bench check         one g_regex_match_simple (for the loader proof)
 *
 * Each line is its own subject: over one large string, GLib's matching
 * loops are quadratic (GLib leaves out PCRE2_NO_UTF_CHECK, so every call
 * checks the UTF-8 of the rest of the subject).
 * Prints counts and an FNV-1a hash of everything matched or produced. */
#include <glib.h>
#include <stdio.h>
#include <string.h>

/* Park-Miller LCG, fixed seed: the same text everywhere. */
static guint64 seed = 20261118;
static guint32 rnd(guint32 n) {
  seed = (seed * 16807) % 2147483647;
  return (guint32)(seed % n);
}

static guint64 hash = 1469598103934665603ULL;
static void mix(const char *s, gsize n) {
  for (gsize i = 0; i < n; i++) {
    hash ^= (guchar)s[i];
    hash *= 1099511628211ULL;
  }
  hash ^= 0xff;
  hash *= 1099511628211ULL;
}

static const char *users[] = {"alice", "bob", "carol", "dave", "erin", "frank",
                              "grace", "heidi", "mallory", "trent"};
static const char *domains[] = {"example.com", "mail.example.org", "corp.test",
                                "uni.example.ac.uk"};
static const char *methods[] = {"GET", "GET", "GET", "POST", "PUT", "DELETE"};
static const char *areas[] = {"users", "orders", "items", "search", "reports"};
static const char *words[] = {"cache", "backend", "refresh", "timeout",
                              "retry", "session", "upstream", "header"};

#ifndef MATCH_LINES
#define MATCH_LINES 200000
#endif
#ifndef REPLACE_LINES
#define REPLACE_LINES 400000
#endif
#ifndef SPLIT_LINES
#define SPLIT_LINES 100000
#endif

static GString *gen(int lines) {
  GString *t = g_string_sized_new((gsize)lines * 200);
  /* Every value is drawn into a local, in this order, before it is
   * printed: C leaves the order of a call's arguments unspecified. */
  for (int i = 0; i < lines; i++) {
    const char *u = users[rnd(10)];
    guint32 mon = rnd(12) + 1, day = rnd(28) + 1, hh = rnd(24), mm = rnd(60), ss = rnd(60);
    guint32 host = rnd(16), ip1 = rnd(256), ip2 = rnd(256), ip3 = rnd(256);
    const char *method = methods[rnd(6)];
    guint32 ver = rnd(2) + 1;
    const char *area = areas[rnd(5)];
    guint32 id = rnd(100000);
    guint32 status = rnd(4) ? 200 : 500 + rnd(4);
    guint32 bytes = rnd(65536);
    g_string_append_printf(t,
        "2026-%02u-%02u %02u:%02u:%02u host=web-%02u user=%s ip=10.%u.%u.%u "
        "method=%s path=/api/v%u/%s/%u status=%u bytes=%u",
        mon, day, hh, mm, ss, host, u, ip1, ip2, ip3, method, ver, area, id, status, bytes);
    if (rnd(3) == 0) {
      guint32 n = rnd(100);
      const char *dom = domains[rnd(4)];
      g_string_append_printf(t, " email=%s.%u@%s", u, n, dom);
    }
    const char *w[6];
    for (int k = 0; k < 6; k++) w[k] = words[rnd(8)];
    g_string_append_printf(t, " tags=%s,%s; %s | %s msg=\"%s %s\"\n",
        w[0], w[1], w[2], w[3], w[4], w[5]);
  }
  return t;
}

static GRegex *compile(const char *pat, GRegexCompileFlags flags) {
  GError *err = NULL;
  GRegex *re = g_regex_new(pat, flags, 0, &err);
  if (re == NULL) {
    fprintf(stderr, "g_regex_new %s: %s\n", pat, err->message);
    exit(2);
  }
  return re;
}

/* Every match of each pattern in each line, with each group. */
static void match(char **lines) {
  static const char *pats[] = {
      "[\\w.+-]+@[\\w-]+(?:\\.[\\w-]+)+",
      "\\b(\\d{1,3})\\.(\\d{1,3})\\.(\\d{1,3})\\.(\\d{1,3})\\b",
      "(?<y>\\d{4})-(?<m>\\d{2})-(?<d>\\d{2}) (\\d{2}):(\\d{2})",
      "status=5\\d\\d",
      "(\\w+)=(\"[^\"]*\"|\\S+)",
  };
  for (gsize p = 0; p < G_N_ELEMENTS(pats); p++) {
    GRegex *re = compile(pats[p], G_REGEX_OPTIMIZE);
    long n = 0;
    for (char **l = lines; *l != NULL; l++) {
      GMatchInfo *mi = NULL;
      g_regex_match(re, *l, 0, &mi);
      while (g_match_info_matches(mi)) {
        int groups = g_match_info_get_match_count(mi);
        for (int g = 0; g < groups; g++) {
          int s, e;
          if (g_match_info_fetch_pos(mi, g, &s, &e) && s >= 0)
            mix(*l + s, (gsize)(e - s));
        }
        n++;
        g_match_info_next(mi, NULL);
      }
      g_match_info_free(mi);
    }
    g_regex_unref(re);
    printf("match %zu: %ld\n", p, n);
  }
}

/* g_regex_replace on each line, back-references in the replacement. */
static void replace(char **lines) {
  static const char *pats[][2] = {
      {"(\\d{4})-(\\d{2})-(\\d{2})", "\\3/\\2/\\1"},
      {"user=(?<u>\\w+) ip=(\\S+)", "ip=\\2 user=\\g<u>"},
      {"/api/v(\\d)/(\\w+)/(\\d+)", "/\\2/\\3?v=\\1"},
  };
  for (gsize p = 0; p < G_N_ELEMENTS(pats); p++) {
    GRegex *re = compile(pats[p][0], 0);
    gsize bytes = 0;
    for (char **l = lines; *l != NULL; l++) {
      GError *err = NULL;
      char *out = g_regex_replace(re, *l, -1, 0, pats[p][1], 0, &err);
      if (out == NULL) {
        fprintf(stderr, "g_regex_replace: %s\n", err->message);
        exit(2);
      }
      mix(out, strlen(out));
      bytes += strlen(out);
      g_free(out);
    }
    printf("replace %zu: %zu bytes\n", p, bytes);
    g_regex_unref(re);
  }
}

/* g_regex_split_simple on each line: GLib compiles the pattern per call. */
static void split_simple(char **lines) {
  long n = 0;
  for (char **l = lines; *l != NULL; l++) {
    char **tok = g_regex_split_simple("\\s*[,;|]\\s*|\\s+", *l, 0, 0);
    for (char **k = tok; *k != NULL; k++) {
      mix(*k, strlen(*k));
      n++;
    }
    g_strfreev(tok);
  }
  printf("split-simple: %ld tokens\n", n);
}

int main(int argc, char **argv) {
  if (argc != 2) {
    fprintf(stderr, "usage: bench match|replace|split-simple|check\n");
    return 2;
  }
  const char *c = argv[1];
  if (strcmp(c, "check") == 0) {
    printf("%d\n", g_regex_match_simple("a+b", "xaab", 0, 0));
    return 0;
  }
  int lines;
  void (*run)(char **);
  if (strcmp(c, "match") == 0) {
    lines = MATCH_LINES;
    run = match;
  } else if (strcmp(c, "replace") == 0) {
    lines = REPLACE_LINES;
    run = replace;
  } else if (strcmp(c, "split-simple") == 0) {
    lines = SPLIT_LINES;
    run = split_simple;
  } else {
    fprintf(stderr, "unknown case %s\n", c);
    return 2;
  }
  GString *t = gen(lines);
  /* One subject per line, as GLib programs read files. */
  char **v = g_strsplit(t->str, "\n", -1);
  g_free(v[lines]); /* the empty string after the last newline */
  v[lines] = NULL;
  run(v);
  g_strfreev(v);
  printf("text %zu bytes, hash %016llx\n", t->len, (unsigned long long)hash);
  g_string_free(t, TRUE);
  return 0;
}
