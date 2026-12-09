-- bench/consumers/varnish/requests.lua: wrk script; every connection walks
-- the requests file (wrk's first argument after --) in order, round robin.
-- A line is path, User-Agent, Cookie and Accept-Language, tab-separated;
-- "-" sends no header.
local reqs = {}
local i = 0
local names = { "User-Agent", "Cookie", "Accept-Language" }

function init(args)
  for line in io.lines(args[1]) do
    if line ~= "" and line:sub(1, 1) ~= "#" then
      local f = {}
      for v in (line .. "\t"):gmatch("([^\t]*)\t") do f[#f + 1] = v end
      local h = {}
      for k, n in ipairs(names) do
        if f[k + 1] and f[k + 1] ~= "-" then h[n] = f[k + 1] end
      end
      reqs[#reqs + 1] = wrk.format("GET", f[1], h)
    end
  end
  if #reqs == 0 then error("no requests in " .. tostring(args[1])) end
end

function request()
  i = i % #reqs + 1
  return reqs[i]
end
