/*
 * tests/consumers/postgis/parse_address.c: address_standardizer's
 * parse_address() without PostgreSQL (README.md). Each stdin line goes
 * through parseaddress() from parseaddress-api.c, as parse_address() in
 * address_parser.c calls it (a zeroed state hash, load_state_hash, then
 * parseaddress on a copy of the string), and is printed as PostgreSQL
 * prints the resulting record: (num,street,street2,address1,city,state,
 * zip,zipplus,country), NULL fields empty, a field quoted when it is empty
 * or holds a space, quote, backslash, parenthesis or comma.
 */
#include <ctype.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

#include "parseaddress-api.h"

static void field(const char *v, int last) {
  int quote = 0;
  const char *p;
  if (v) {
    quote = *v == '\0';
    for (p = v; *p && !quote; p++)
      quote = *p == '"' || *p == '\\' || *p == '(' || *p == ')' ||
              *p == ',' || isspace((unsigned char)*p);
    if (quote) putchar('"');
    for (p = v; *p; p++) {
      if (*p == '"' || *p == '\\') putchar(*p);
      putchar(*p);
    }
    if (quote) putchar('"');
  }
  putchar(last ? ')' : ',');
}

int main(void) {
  char line[4096];
  while (fgets(line, sizeof line, stdin)) {
    HHash *stH;
    ADDRESS *a;
    char *s;
    int err = 0;
    line[strcspn(line, "\n")] = '\0';
    stH = calloc(1, sizeof(HHash));
    if (!stH || load_state_hash(stH) != 0) {
      fprintf(stderr, "load_state_hash failed\n");
      return 2;
    }
    s = strdup(line);
    if (!s) return 2;
    a = parseaddress(stH, s, &err);
    if (!a) {
      printf("ERROR %d\n", err);
    } else {
      putchar('(');
      field(a->num, 0);
      field(a->street, 0);
      field(a->street2, 0);
      field(a->address1, 0);
      field(a->city, 0);
      field(a->st, 0);
      field(a->zip, 0);
      field(a->zipplus, 0);
      field(a->cc, 1);
      putchar('\n');
    }
    fflush(stdout);
    free_state_hash(stH);
  }
  return 0;
}
