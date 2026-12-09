<?php
// bench/consumers/php/bench.php CASE: one preg_* microbenchmark (README.md).
// Prints the case's result (a count or checksum), which must be the same
// on libpcre2 and cg-pcre2; php.sh times the whole process. The inputs come
// from mt_rand with a fixed seed.

mt_srand(182);
$words = explode(' ', 'the of and to in is was for on that with as by at from his '
    . 'Holmes Watson street cache server request user admin error timeout value');

function sentence($words, $n) {
    $s = [];
    for ($i = 0; $i < $n; $i++) {
        $s[] = $words[mt_rand(0, count($words) - 1)];
    }
    return implode(' ', $s);
}

function check($ok) {
    if (!$ok) {
        fwrite(STDERR, 'preg error: ' . preg_last_error_msg() . "\n");
        exit(2);
    }
}

$case = $argv[1] ?? '';
switch ($case) {
case 'match':
    // Form validation: e-mail, date and identifier checks on 20000
    // generated values, 200 rounds.
    $values = [];
    for ($i = 0; $i < 20000; $i++) {
        switch (mt_rand(0, 3)) {
        case 0: $values[] = sentence($words, 2) . mt_rand(1, 99) . '@example' . mt_rand(1, 9) . '.com'; break;
        case 1: $values[] = sprintf('%04d-%02d-%02d', mt_rand(1990, 2030), mt_rand(1, 13), mt_rand(1, 31)); break;
        case 2: $values[] = 'user_' . mt_rand(1, 100000); break;
        default: $values[] = sentence($words, 4);
        }
    }
    $n = 0;
    for ($r = 0; $r < 200; $r++) {
        foreach ($values as $v) {
            $n += preg_match('/^[\w.+-]+@[\w-]+(?:\.[\w-]+)+$/', str_replace(' ', '.', $v));
            if (preg_match('/^(\d{4})-(0[1-9]|1[0-2])-(\d{2})$/', $v, $m)) {
                $n += (int)$m[2];
            }
            $n += preg_match('/^[a-z_][a-z0-9_]{2,31}$/i', $v);
        }
    }
    echo "$n\n";
    break;

case 'replace-callback':
    // Template rendering: {{ name }} and {{ name|filter }} placeholders
    // replaced through a callback, 50000 renders of a template with 60 of them.
    $tpl = '';
    for ($i = 0; $i < 60; $i++) {
        $tpl .= sentence($words, 8) . ' {{ ' . $words[$i % count($words)]
            . ($i % 3 ? '' : '|upper') . ' }} ';
    }
    $len = 0;
    $out = '';
    for ($r = 0; $r < 50000; $r++) {
        $out = preg_replace_callback('/\{\{\s*(\w+)(?:\|(\w+))?\s*\}\}/', function ($m) use ($r) {
            $v = $m[1] . $r;
            return isset($m[2]) && $m[2] === 'upper' ? strtoupper($v) : $v;
        }, $tpl);
        check($out !== null);
        $len += strlen($out);
    }
    echo $len, ' ', md5($out), "\n";
    break;

case 'split':
    // Tokenizing: CSV-ish lines split on commas, semicolons and runs of
    // spaces, 30000 lines, 40 rounds.
    $lines = [];
    for ($i = 0; $i < 30000; $i++) {
        $lines[] = str_replace(['of ', 'and '], ['of, ', 'and ;  '], sentence($words, 12));
    }
    $n = 0;
    for ($r = 0; $r < 40; $r++) {
        foreach ($lines as $l) {
            $p = preg_split('/\s*[,;]\s*|\s+/', $l, -1, PREG_SPLIT_NO_EMPTY);
            check($p !== false);
            $n += count($p);
        }
    }
    echo "$n\n";
    break;

case 'route':
    // A router: 50 route patterns with named groups, tried in order for
    // each of 20000 request paths (Symfony-style, without its combined
    // regex), 20 rounds.
    $routes = [];
    $areas = ['users', 'orders', 'items', 'carts', 'reports', 'teams', 'files', 'tags', 'search', 'admin'];
    foreach ($areas as $a) {
        $routes[] = "#^/api/v1/$a$#";
        $routes[] = "#^/api/v1/$a/(?<id>\\d+)$#";
        $routes[] = "#^/api/v1/$a/(?<id>\\d+)/(?<sub>[a-z]+)$#";
        $routes[] = "#^/api/v1/$a/(?<id>\\d+)/(?<sub>[a-z]+)/(?<sid>\\d+)$#";
        $routes[] = "#^/$a/(?<slug>[\\w-]+)\\.(?<fmt>html|json)$#";
    }
    $paths = [];
    for ($i = 0; $i < 20000; $i++) {
        $a = $areas[mt_rand(0, count($areas) - 1)];
        switch (mt_rand(0, 5)) {
        case 0: $paths[] = "/api/v1/$a"; break;
        case 1: $paths[] = "/api/v1/$a/" . mt_rand(1, 99999); break;
        case 2: $paths[] = "/api/v1/$a/" . mt_rand(1, 999) . '/comments'; break;
        case 3: $paths[] = "/api/v1/$a/" . mt_rand(1, 999) . '/notes/' . mt_rand(1, 99); break;
        case 4: $paths[] = "/$a/" . str_replace(' ', '-', sentence($words, 3)) . '.json'; break;
        default: $paths[] = "/nowhere/$a/" . mt_rand(1, 99);
        }
    }
    $sum = 0;
    for ($r = 0; $r < 20; $r++) {
        foreach ($paths as $p) {
            foreach ($routes as $k => $re) {
                if (preg_match($re, $p, $m)) {
                    $sum += $k + count($m);
                    break;
                }
            }
        }
    }
    echo "$sum\n";
    break;

case 'compile':
    // Compile-heavy: 100000 distinct patterns, so every call misses PHP's
    // per-process pattern cache (4096 entries) and compiles.
    $n = 0;
    for ($i = 0; $i < 100000; $i++) {
        $n += preg_match("/^(?:item|entry)-$i-(\\d+)(?:-[a-z]+)?$/", "item-$i-42-x", $m);
        $n += (int)($m[1] ?? 0);
    }
    echo "$n\n";
    break;

default:
    fwrite(STDERR, "usage: bench.php match|replace-callback|split|route|compile\n");
    exit(2);
}
