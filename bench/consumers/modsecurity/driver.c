/* bench/consumers/modsecurity/driver.c: libmodsecurity's C API, as a web
 * server connector drives it.
 *
 *     driver CONF REQUESTS
 *
 * Loads CONF once, then sends each line of REQUESTS through one
 * transaction: connection, URI, request headers, request body, logging,
 * stopping at the first disruptive intervention as nginx's connector does.
 * A line is METHOD, URI, User-Agent, Content-Type and body, separated by
 * tabs (genreq.awk). Prints, per request, its line number, the status
 * (200 when no rule intervened) and the sorted ids of the rules that
 * logged a message. */
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

#include <modsecurity/intervention.h>
#include <modsecurity/modsecurity.h>
#include <modsecurity/rules_set.h>
#include <modsecurity/transaction.h>

static long ids[4096];
static int nids;

/* The log callback: one message per logged rule match, [id "N"]. */
static void on_log(void *data, const void *msg) {
  (void)data;
  const char *p = msg;
  while (p && (p = strstr(p, "[id \"")) != NULL) {
    p += 5;
    if (nids < (int)(sizeof ids / sizeof ids[0]))
      ids[nids++] = strtol(p, NULL, 10);
  }
}

static int cmp(const void *a, const void *b) {
  long x = *(const long *)a, y = *(const long *)b;
  return (x > y) - (x < y);
}

/* intervened T STATUS: whether T has a disruptive intervention; if so,
 * its status goes to STATUS. */
static int intervened(Transaction *t, int *status) {
  ModSecurityIntervention it = {200, 0, NULL, NULL, 0};
  int d = msc_intervention(t, &it) && it.disruptive;
  if (d)
    *status = it.status;
  free(it.url);
  free(it.log);
  return d;
}

static void header(Transaction *t, const char *k, const char *v) {
  msc_add_n_request_header(t, (const unsigned char *)k, strlen(k),
                           (const unsigned char *)v, strlen(v));
}

int main(int argc, char **argv) {
  if (argc != 3) {
    fprintf(stderr, "usage: driver CONF REQUESTS\n");
    return 2;
  }
  ModSecurity *msc = msc_init();
  msc_set_connector_info(msc, "cg-pcre2 bench driver");
  msc_set_log_cb(msc, on_log);
  RulesSet *rules = msc_create_rules_set();
  const char *err = NULL;
  if (msc_rules_add_file(rules, argv[1], &err) < 0) {
    fprintf(stderr, "driver: %s: %s\n", argv[1], err ? err : "?");
    return 1;
  }
  FILE *in = fopen(argv[2], "r");
  if (!in) {
    perror(argv[2]);
    return 1;
  }
  char *line = NULL;
  size_t cap = 0;
  long n = 0;
  while (getline(&line, &cap, in) > 0) {
    n++;
    line[strcspn(line, "\n")] = 0;
    char *f[5] = {"", "", "", "", ""};
    char *s = line;
    for (int k = 0; k < 5 && s; k++) {
      f[k] = s;
      s = strchr(s, '\t');
      if (s)
        *s++ = 0;
    }
    nids = 0;
    int status = 200;
    size_t blen = strlen(f[4]);
    char clen[32];
    snprintf(clen, sizeof clen, "%zu", blen);
    Transaction *t = msc_new_transaction(msc, rules, NULL);
    msc_process_connection(t, "192.0.2.10", 40000 + (int)(n % 20000),
                           "127.0.0.1", 80);
    msc_process_uri(t, f[1], f[0], "1.1");
    if (!intervened(t, &status)) {
      header(t, "Host", "shop.example.com");
      header(t, "User-Agent", f[2]);
      header(t, "Accept", "text/html,application/xhtml+xml,*/*;q=0.8");
      header(t, "Accept-Language", "en-US,en;q=0.9");
      header(t, "Accept-Encoding", "gzip, deflate, br");
      header(t, "Connection", "keep-alive");
      if (blen) {
        header(t, "Content-Type", f[3]);
        header(t, "Content-Length", clen);
      }
      msc_process_request_headers(t);
      if (!intervened(t, &status)) {
        if (blen)
          msc_append_request_body(t, (const unsigned char *)f[4], blen);
        msc_process_request_body(t);
        intervened(t, &status);
      }
    }
    msc_process_logging(t);
    msc_transaction_cleanup(t);
    qsort(ids, nids, sizeof ids[0], cmp);
    printf("%ld %d", n, status);
    for (int k = 0; k < nids; k++)
      if (k == 0 || ids[k] != ids[k - 1])
        printf("%c%ld", k ? ',' : ' ', ids[k]);
    printf("%s\n", nids ? "" : " -");
  }
  free(line);
  fclose(in);
  msc_rules_cleanup(rules);
  msc_cleanup(msc);
  return 0;
}
