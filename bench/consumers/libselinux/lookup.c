/* bench/consumers/libselinux/lookup.c FILE_CONTEXTS < LIST: one
 * selabel_open of FILE_CONTEXTS, then a selabel_lookup per line of LIST
 * ("d PATH" or "f PATH"), as setfiles does for each file it walks.
 * Prints "PATH\tLABEL" per line. */
#include <selinux/label.h>
#include <selinux/selinux.h>
#include <stdio.h>
#include <string.h>
#include <sys/stat.h>

int main(int argc, char **argv) {
  if (argc != 2) {
    fprintf(stderr, "usage: lookup FILE_CONTEXTS < LIST\n");
    return 2;
  }
  struct selinux_opt opt = {SELABEL_OPT_PATH, argv[1]};
  struct selabel_handle *h = selabel_open(SELABEL_CTX_FILE, &opt, 1);
  if (!h) {
    perror("selabel_open");
    return 1;
  }
  char line[4096];
  while (fgets(line, sizeof line, stdin)) {
    line[strcspn(line, "\n")] = 0;
    if (strlen(line) < 3 || line[1] != ' ') continue;
    mode_t mode = line[0] == 'd' ? S_IFDIR : S_IFREG;
    char *con = NULL;
    if (selabel_lookup(h, &con, line + 2, mode) == 0) {
      printf("%s\t%s\n", line + 2, con);
      freecon(con);
    } else {
      printf("%s\t<<none>>\n", line + 2);
    }
  }
  selabel_close(h);
  return 0;
}
