#!/bin/sh
# tests/consumers/openresty/run.sh: OpenResty built against Wolfi's
# pcre2-dev, with the ngx.re tests of its bundled lua-nginx-module and
# lua-resty-core run through Test::Nginx on cg-pcre2's libpcre2-8
# (README.md). ngx.re.* is nginx's most demanding regex surface: the j
# (pcre2_jit_compile) and d (pcre2_dfa_match) flags, match limits, named
# captures, gsub and split.
#
# The suite runs twice: first on the system libpcre2-8 (the baseline, for
# the log), then on cg-pcre2's, in file order (TEST_NGINX_NO_SHUFFLE). Test
# ids are DIR/FILE:N for a failing `=== TEST N` block (any of its
# subtests; TAP `# TODO` failures are upstream's own and ignored),
# DIR/FILE:#N for a failing subtest N outside a block, DIR/FILE:exit for
# a file that failed without either, and DIR/FILE:skip for a file that
# skipped; DIR is ngx_lua or lua-resty-core. A failing block whose every
# failing subtest printed "got:" and "expected:" is DIR/FILE:N:WANT>GOT,
# the values the test expects (libpcre2's answer) and the ones it got on
# cg-pcre2 (pairs, #1459).
#
# OPENRESTY_TESTS (a space-separated list of DIR/FILE) narrows the run.
set -eu

# Wolfi openresty-1.31.8.1, which bundles nginx 1.31.8, ngx_lua 0.10.32rc7
# and lua-resty-core 0.1.35rc2 (with their t/ directories).
or_version=1.31.8.1
or_sha256=b569c63b420f80a4ac8466f2deffe73ed93ab760026532e039c3658409a997f4
ngx_lua="ngx_lua-0.10.32rc7"
resty_core="lua-resty-core-0.1.35rc2"
lrucache="lua-resty-lrucache-0.15"
jobs=$(nproc 2> /dev/null || echo 4)

# Test::Nginx from CPAN, and the modules it needs that Wolfi does not
# package (the rest are in `packages`): NAME-VERSION SHA256 AUTHOR-PATH.
cpan="
Test-Nginx-0.32 8b47ac9d3489ab2289cb2d8bbdbf059878b8fef222b6fe74ad6148e1a280a6dc A/AG/AGENT
Test-Base-0.89 2794a1aaaeb1d3a287dd2c7286258663796562f7db9ccc6b424bc4f1de8ad014 I/IN/INGY
Spiffy-0.46 8f58620a8420255c49b6c43c5ff5802bd25e4f09240c51e5bf2b022833d41da3 I/IN/INGY
Test-LongString-0.17 abc4349eaf04d1bec1e464166a3018591ea846d8f3c5c9c8af4ac4905d3e974f R/RG/RGARCIA
List-MoreUtils-0.430 63b1f7842cd42d9b538d1e34e0330de5ff1559e4c2737342506418276f646527 R/RE/REHSACK
Exporter-Tiny-1.006003 6499f09a6432cf87b133fb9580a8a9a9a6c566821346b1fdee95f7b64c0317b1 T/TO/TOBYINK
"

# The ngx.re tests: match, gmatch, sub and gsub, each plain, with the o
# (compile once), j (JIT) and d (DFA) flags; ngx.re.find; and
# lua-resty-core's FFI implementation of the same, with ngx.re.split and
# ngx.re.opt.
tests="
ngx_lua/034-match.t ngx_lua/035-gmatch.t ngx_lua/036-sub.t ngx_lua/037-gsub.t
ngx_lua/038-match-o.t ngx_lua/039-sub-o.t ngx_lua/040-gsub-o.t
ngx_lua/047-match-jit.t ngx_lua/049-gmatch-jit.t ngx_lua/051-sub-jit.t
ngx_lua/053-gsub-jit.t
ngx_lua/048-match-dfa.t ngx_lua/050-gmatch-dfa.t ngx_lua/052-sub-dfa.t
ngx_lua/054-gsub-dfa.t
ngx_lua/120-re-find.t
lua-resty-core/re-base.t lua-resty-core/re-bugs.t lua-resty-core/re-find.t
lua-resty-core/re-gmatch.t lua-resty-core/re-match.t lua-resty-core/re-opt.t
lua-resty-core/re-split.t lua-resty-core/re-sub.t
"
tests=${OPENRESTY_TESTS:-$tests}

src=$(sh "$CG_PCRE2_HARNESS" fetch \
  "https://openresty.org/download/openresty-$or_version.tar.gz" "$or_sha256")
tar -xzf "$src"

# Test::Nginx and its modules, used in place (PERL5LIB) rather than
# installed.
perl5lib=
echo "$cpan" | while read -r dist sha path; do
  [ -n "$dist" ] || continue
  f=$(sh "$CG_PCRE2_HARNESS" fetch \
    "https://cpan.metacpan.org/authors/id/$path/$dist.tar.gz" "$sha")
  tar -xzf "$f"
done
for d in $(echo "$cpan" | awk 'NF { print $1 }'); do
  perl5lib="$perl5lib${perl5lib:+:}$CG_PCRE2_WORK/$d/lib"
done

# Build and install into the work directory. configure must pick the
# system PCRE2 (Wolfi's pcre2-dev headers and libpcre2-8.so), with JIT
# support on, as Wolfi's build does. --with-debug (which Wolfi's build
# does not use) is for the tests: the j-flag tests look for ngx_lua's
# debug-level "pcre2 JIT compiled successfully" log line.
prefix=$CG_PCRE2_WORK/openresty
cd "openresty-$or_version"
echo "configure openresty $or_version"
./configure --prefix="$prefix" --with-pcre-jit --with-debug -j"$jobs" \
  > ../configure.log 2>&1 || { tail -n 30 ../configure.log; exit 1; }
grep -q 'using system PCRE2 library' ../configure.log ||
  { echo "configure did not pick the system PCRE2 library"; exit 1; }
echo "build openresty $or_version (-j$jobs)"
make -j"$jobs" > ../make.log 2>&1 || { tail -n 30 ../make.log; exit 1; }
make install > ../install.log 2>&1 || { tail -n 30 ../install.log; exit 1; }
cd ..
nginx=$prefix/nginx/sbin/nginx
"$nginx" -V 2>&1 | sed -n 's/^nginx version: /built /p'

# The proof the harness requires: OpenResty initialized cg-pcre2's library.
sh "$CG_PCRE2_HARNESS" loaded "$nginx" -V

# lua-resty-core's tests find lua-resty-lrucache next to them.
bundle=$CG_PCRE2_WORK/openresty-$or_version/bundle
ln -s "$lrucache" "$bundle/lua-resty-lrucache"

# pairs FILE LOG: for each failing `=== TEST N` block of FILE's TAP output
# LOG whose every failing subtest printed Test::More's "got: ..." and
# "expected: ..." diagnostics, a "FILE:N<TAB>WANT<TAB>GOT" line: the
# distinct expected values (the block's, which are libpcre2's answer) and
# got values (cg-pcre2's), comma-joined (#1459). A value that is
# "error: pcre_exec() failed: -N" is written as -N, any other as its
# cksum CRC. A block with another kind of failure gets no line.
pairs() {
  awk -v q="'" '
    function value(s) { v = s; open = (s ~ "^" q) && !(length(s) > 1 && s ~ q "$") }
    function done() {
      if (cur == "") { key = ""; return }
      if (key == "got") g = v
      else { nd[cur]++; pair[cur, nd[cur]] = v SUBSEP g; g = "" }
      key = ""
    }
    open { v = v "\\n" substr($0, 3); if ($0 ~ q "$") { open = 0; done() }; next }
    /^ok / || (/^not ok / && /# *TODO/) { cur = ""; next }
    /^not ok [0-9]+/ {
      cur = match($0, / TEST [0-9]+:/) ? substr($0, RSTART + 6, RLENGTH - 7) : "#" $3
      nf[cur]++; if (!(cur in seen)) { seen[cur] = 1; order[++n] = cur }; next }
    /^#          got: / { key = "got"; value(substr($0, 17)); if (!open) done(); next }
    /^#     expected: / { key = "exp"; value(substr($0, 17)); if (!open) done(); next }
    END {
      for (i = 1; i <= n; i++) {
        c = order[i]
        if (c ~ /^#/ || nd[c] != nf[c]) continue
        for (j = 1; j <= nd[c]; j++) { split(pair[c, j], p, SUBSEP); print c "\t" p[1] "\t" p[2] }
      }
    }' "$2" | while IFS="$(printf '\t')" read -r n want got; do
      printf '%s\t%s\t%s\n' "$1:$n" "$(pair_tok "$want")" "$(pair_tok "$got")"
    done | sort -u | awk -F '\t' '
      { if ($1 != id) { if (id != "") print id ":" w ">" g; id = $1; w = $2; g = $3; next }
        if (index("," w ",", "," $2 ",") == 0) w = w "," $2
        if (index("," g ",", "," $3 ",") == 0) g = g "," $3 }
      END { if (id != "") print id ":" w ">" g }'
}
# pair_tok VALUE: -N for "error: pcre_exec() failed: -N" (quoted, with
# its newline as \n), else VALUE's cksum CRC.
pair_tok() {
  case $1 in
    "'error: pcre_exec() failed: -"*'\n'"'") n=${1#*failed: }; n=${n%??"'"}
      case $n in -[0-9]*) case ${n#-} in *[!0-9]*) ;; *) echo "$n"; return ;; esac ;; esac ;;
  esac
  printf '%s' "$1" | cksum | cut -d' ' -f1
}

# suite LABEL [LIBDIR]: run every test file, with LD_LIBRARY_PATH=LIBDIR
# if given, and write ../LABEL.failures. Each file's TAP output is in
# LABEL/DIR/FILE.log.
suite() {
  label=$1
  : > "$CG_PCRE2_WORK/$label.failures"
  for t in $tests; do
    case ${t%%/*} in
      ngx_lua) dir=$bundle/$ngx_lua ;;
      lua-resty-core) dir=$bundle/$resty_core ;;
      *) echo "bad test $t"; exit 1 ;;
    esac
    log=$CG_PCRE2_WORK/$label/$t.log
    mkdir -p "${log%/*}"
    rc=0
    out=$(cd "$dir" && PATH=$prefix/nginx/sbin:$PATH PERL5LIB=$perl5lib \
      TEST_NGINX_BINARY=$nginx TEST_NGINX_NO_SHUFFLE=1 LD_LIBRARY_PATH=${2:-} \
      perl "t/${t#*/}" 2>&1) || rc=$?
    printf '%s\n' "$out" > "$log"
    ids=$(printf '%s\n' "$out" | awk -v t="$t" '
      /^not ok [0-9]+/ && !/# *TODO/ {
        if (match($0, / TEST [0-9]+:/)) print t ":" substr($0, RSTART + 6, RLENGTH - 7)
        else print t ":#" $3
      }' | sort -u)
    # A block with both answers in its diagnostics carries them (pairs),
    # only when the file ran to its end: one that died or broke its plan
    # ("Looks like your test exited with", "Looks like you planned")
    # keeps bare ids, which no pinned line matches.
    if [ -n "$ids" ] && ! printf '%s\n' "$out" |
      grep -q '^# Looks like \(your test exited with\|you planned\)'; then
      p=$(pairs "$t" "$log")
      ids=$(echo "$ids" | while read -r id; do
        l=$(printf '%s\n' "$p" | awk -v id="$id" 'index($0, id ":") == 1' | head -n 1)
        echo "${l:-$id}"
      done)
    fi
    if printf '%s\n' "$out" | grep -q '^1\.\.0 # SKIP'; then
      echo "not ok $t: skipped: $(printf '%s\n' "$out" | sed -n 's/^1\.\.0 # SKIP *//p')"
      echo "$t:skip" >> "$CG_PCRE2_WORK/$label.failures"
    elif [ -n "$ids" ]; then
      echo "not ok $t: $(echo "$ids" | paste -sd ' ' -)"
      echo "$ids" >> "$CG_PCRE2_WORK/$label.failures"
    elif [ "$rc" != 0 ]; then
      echo "not ok $t: exited $rc"
      printf '%s\n' "$out" | tail -n 5 | sed 's/^/    /'
      echo "$t:exit" >> "$CG_PCRE2_WORK/$label.failures"
    else
      echo "ok $t ($(printf '%s\n' "$out" | grep -c '^ok '))"
    fi
  done
}

echo "== ngx.re tests on the system libpcre2-8"
suite system-libpcre2
echo "baseline failures (system libpcre2-8): $(paste -sd ' ' system-libpcre2.failures)"

echo "== ngx.re tests on cg-pcre2"
suite cg-pcre2 "$CG_PCRE2_LIB"
cat cg-pcre2.failures >> "$CG_PCRE2_FAILURES"
echo "failures on cg-pcre2: $(wc -l < cg-pcre2.failures | tr -d ' ')"
