/* bench/consumers/peakrss.c: peakrss FILE CMD [ARG...] runs CMD, writes
 * its peak resident memory in KiB to FILE and exits with CMD's status
 * (128 + the signal when a signal ended it, as sh reports it). The peak
 * is the child's ru_maxrss from wait4: the largest of CMD's own and of
 * each descendant it waited for, across exec (lib.sh's `measure`). */
#include <errno.h>
#include <stdio.h>
#include <sys/resource.h>
#include <sys/wait.h>
#include <unistd.h>

int main(int argc, char **argv) {
  if (argc < 3) {
    fprintf(stderr, "usage: peakrss FILE CMD [ARG...]\n");
    return 2;
  }
  pid_t pid = fork();
  if (pid < 0) {
    perror("peakrss: fork");
    return 2;
  }
  if (pid == 0) {
    execvp(argv[2], argv + 2);
    perror(argv[2]);
    _exit(127);
  }
  int st;
  struct rusage ru;
  while (wait4(pid, &st, 0, &ru) < 0) {
    if (errno != EINTR) {
      perror("peakrss: wait4");
      return 2;
    }
  }
  FILE *f = fopen(argv[1], "w");
  if (f == NULL || fprintf(f, "%ld\n", ru.ru_maxrss) < 0 || fclose(f) != 0) {
    perror(argv[1]);
    return 2;
  }
  return WIFEXITED(st) ? WEXITSTATUS(st) : 128 + WTERMSIG(st);
}
