-- tests/consumers/rspamd/limits.lua: the limits differential (README.md),
-- run with `rspamadm lua` once on the system libpcre2-8 and once on
-- cg-pcre2's. Each case matches one rspamd_regexp (rspamd's own compile
-- flags, match context and limits: match 1000000, depth 100000, heap
-- 64 MiB; JIT with a 1 MiB stack where libpcre2 has it) against a subject
-- built from a repeated unit, and prints `ID<TAB>true|false`. rspamd turns
-- a limit error into "no match" (false), so a case near a limit shows
-- where each library stops; run.sh reports every ID whose answer differs.
local rspamd_regexp = require "rspamd_regexp"

-- id, pattern, unit, count, tail
local cases = {
  -- A repeated group pushes a backtracking frame per iteration: on
  -- libpcre2 that is the JIT stack (rspamd's 1 MiB). cg-pcre2 runs the
  -- regular ones on its linear engine, which has no depth (ABI-013), and
  -- the backreference one on its backtracking matcher, under the depth
  -- limit (ABI-004).
  {'group-repeat-1000', [[^(?:a|b)*c]], 'a', 1000, 'c'},
  {'group-repeat-46000', [[^(?:a|b)*c]], 'a', 46000, 'c'},
  {'group-repeat-60000', [[^(?:a|b)*c]], 'a', 60000, 'c'},
  {'group-backref-10000', [[^(?:(a)|b)*c\1]], 'a', 10000, 'ca'},
  {'group-backref-30000', [[^(?:(a)|b)*c\1]], 'a', 30000, 'ca'},
  {'group-backref-60000', [[^(?:(a)|b)*c\1]], 'a', 60000, 'ca'},
  {'nested-10000', [[^(?:(?:a|b)+,)*c]], 'ab,', 10000, 'c'},
  {'nested-25000', [[^(?:(?:a|b)+,)*c]], 'ab,', 25000, 'c'},
  {'nested-40000', [[^(?:(?:a|b)+,)*c]], 'ab,', 40000, 'c'},
  -- More than 128 captures: rspamd does not JIT-compile the pattern, so
  -- libpcre2's interpreter runs it and its frames (about 2 KiB each with
  -- 131 captures) meet the 64 MiB heap limit first.
  {'heap-10000', [[^(?:a|b)*c]] .. string.rep('(d)?', 130), 'a', 10000, 'c'},
  {'heap-30000', [[^(?:a|b)*c]] .. string.rep('(d)?', 130), 'a', 30000, 'c'},
  {'heap-60000', [[^(?:a|b)*c]] .. string.rep('(d)?', 130), 'a', 60000, 'c'},
  -- The match limit: a lazy dot charges a call per character.
  {'lazy-dot-500000', [[^.*?c]], 'a', 500000, 'c'},
  {'lazy-dot-999999', [[^.*?c]], 'a', 999999, 'c'},
  {'lazy-dot-1100000', [[^.*?c]], 'a', 1100000, 'c'},
  -- Catastrophic backtracking trips libpcre2's match limit; cg-pcre2's
  -- linear engine does not backtrack and finds the x (ABI-013).
  {'catastrophic-15', [[(?:a+)+c|x]], 'a', 15, 'bx'},
  {'catastrophic-25', [[(?:a+)+c|x]], 'a', 25, 'bx'},
  -- No limit near: the same answer whatever the library.
  {'class-repeat-1000000', [[^[ab]*c]], 'a', 1000000, 'c'},
  {'utf-1000', [[/^(?:\x{263a}|b)*c$/u]], '\226\152\186', 1000, 'c'},
}

for _, c in ipairs(cases) do
  local id, pat, unit, n, tail = c[1], c[2], c[3], c[4], c[5]
  if pat:sub(1, 1) ~= '/' then pat = '/' .. pat .. '/' end
  local re = rspamd_regexp.create(pat)
  if not re then
    print(id .. '\tcompile-error')
  else
    print(id .. '\t' .. tostring(re:match(string.rep(unit, n) .. tail)))
  end
end
