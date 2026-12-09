-- bench/consumers/haproxy/requests.lua: wrk script; every connection walks
-- the paths file (wrk's first argument after --) in order, round robin,
-- with the browser User-Agent haproxy.sh's curl sends (its second).
local paths = {}
local i = 0
local headers = {}

function init(args)
  for line in io.lines(args[1]) do
    if line ~= "" then paths[#paths + 1] = line end
  end
  if #paths == 0 then error("no paths in " .. tostring(args[1])) end
  headers["User-Agent"] = args[2]
end

function request()
  i = i % #paths + 1
  return wrk.format("GET", paths[i], headers)
end
