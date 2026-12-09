vcl 4.1;
# bench/consumers/varnish/bench.vcl: the usual vcl_recv regex work (URL
# and cookie clean-up, device and language detection, routing), answered
# from vcl_synth so no backend is involved.

backend default none;

sub vcl_recv {
  # Drop tracking parameters, then tidy the query string and slashes.
  set req.http.X-Url = regsuball(req.url, "([?&])(?:utm_[a-z]+|gclid|fbclid|mc_[a-z]+)=[^&]*", "\1");
  set req.http.X-Url = regsuball(req.http.X-Url, "&{2,}", "&");
  set req.http.X-Url = regsub(req.http.X-Url, "\?&", "?");
  set req.http.X-Url = regsub(req.http.X-Url, "[?&]+$", "");
  set req.http.X-Url = regsuball(req.http.X-Url, "/{2,}", "/");
  set req.http.X-Url = regsub(req.http.X-Url, "^((?:/[^/?]+)*)/index\.(?:html?|php)", "\1/");

  if (req.http.User-Agent ~ "(?i)ip(?:hone|od)|android.*mobile|windows phone|blackberry|opera mini") {
    set req.http.X-Device = "mobile";
  } elsif (req.http.User-Agent ~ "(?i)ipad|android|tablet|kindle|silk") {
    set req.http.X-Device = "tablet";
  } elsif (req.http.User-Agent ~ "(?i)bot|crawl|spider|slurp|curl|wget|python-requests") {
    set req.http.X-Device = "bot";
  } else {
    set req.http.X-Device = "desktop";
  }

  # Strip analytics cookies; keep the session.
  set req.http.Cookie = regsuball(req.http.Cookie, "(?:^|;\s*)(?:_ga[_a-z0-9]*|_gid|_fbp|__utm[a-z]|has_js)=[^;]*", "");
  set req.http.Cookie = regsub(req.http.Cookie, "^;\s*", "");
  if (req.http.Cookie ~ "^\s*$") {
    unset req.http.Cookie;
  }

  if (req.http.Accept-Language ~ "^(?i)(?:de|fr|es|it|ja|pt|nl)\b") {
    set req.http.X-Lang = regsub(req.http.Accept-Language, "^(?i)([a-z]{2}).*$", "\1");
  } else {
    set req.http.X-Lang = "en";
  }

  if (req.http.X-Url ~ "^/$") { set req.http.X-Route = "1"; }
  elsif (req.http.X-Url ~ "^/api/v[0-9]+/users/[0-9]+$") { set req.http.X-Route = "2"; }
  elsif (req.http.X-Url ~ "^/api/v[0-9]+/users/[0-9]+/orders(?:\?.*)?$") { set req.http.X-Route = "3"; }
  elsif (req.http.X-Url ~ "^/api/v[0-9]+/orders/[0-9a-f]{8}-[0-9a-f]{4}-[0-9a-f]{4}-[0-9a-f]{4}-[0-9a-f]{12}$") { set req.http.X-Route = "4"; }
  elsif (req.http.X-Url ~ "^/api/v[0-9]+/search\?(?:.*&)?q=[^&]+") { set req.http.X-Route = "5"; }
  elsif (req.http.X-Url ~ "^/api/") { set req.http.X-Route = "6"; }
  elsif (req.http.X-Url ~ "^/products/[a-z-]+/[a-z0-9-]+-[0-9]+\.html$") { set req.http.X-Route = "7"; }
  elsif (req.http.X-Url ~ "^/products/[a-z-]+/?$") { set req.http.X-Route = "8"; }
  elsif (req.http.X-Url ~ "^/(?:blog|news)/[0-9]{4}/[0-9]{2}/[a-z0-9-]+/?$") { set req.http.X-Route = "9"; }
  elsif (req.http.X-Url ~ "^/(?:blog|news)/(?:tag|category)/[a-z0-9-]+/?(?:\?page=[0-9]+)?$") { set req.http.X-Route = "10"; }
  elsif (req.http.X-Url ~ "(?i)\.(?:css|js)(?:\?v=[0-9a-f]+)?$") { set req.http.X-Route = "11"; }
  elsif (req.http.X-Url ~ "(?i)\.(?:png|jpe?g|gif|webp|svg|ico)$") { set req.http.X-Route = "12"; }
  elsif (req.http.X-Url ~ "(?i)\.(?:woff2?|ttf|eot)$") { set req.http.X-Route = "13"; }
  elsif (req.http.X-Url ~ "^/(?:cart|checkout)(?:/|$)") { set req.http.X-Route = "14"; }
  elsif (req.http.X-Url ~ "^/account/(?:login|logout|register|reset)$") { set req.http.X-Route = "15"; }
  elsif (req.http.X-Url ~ "^/account/") { set req.http.X-Route = "16"; }
  elsif (req.http.X-Url ~ "^/search\?(?:.*&)?q=") { set req.http.X-Route = "17"; }
  elsif (req.http.X-Url ~ "^/(?:wp-admin|wp-login\.php|xmlrpc\.php)") { set req.http.X-Route = "18"; }
  elsif (req.http.X-Url ~ "^/(?:sitemap(?:-[0-9]+)?\.xml|robots\.txt)$") { set req.http.X-Route = "19"; }
  elsif (req.http.X-Url ~ "^/(?:de|fr|es|it|ja|pt|nl)/") { set req.http.X-Route = "20"; }
  else { set req.http.X-Route = "none"; }

  return (synth(200));
}

sub vcl_synth {
  set resp.http.Content-Type = "text/plain";
  set resp.body = "route=" + req.http.X-Route + " device=" + req.http.X-Device +
    " lang=" + req.http.X-Lang + " url=" + req.http.X-Url +
    " cookie=" + req.http.Cookie + {"
"};
  return (deliver);
}
