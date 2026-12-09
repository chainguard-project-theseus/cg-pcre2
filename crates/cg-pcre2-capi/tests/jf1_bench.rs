//! Instruction counts per call for PHP-shaped and GNU grep-shaped call
//! sequences through `pcre2_jit_match` (a measurement, not a test):
//! `BENCH_ROW` is template, tokenize, logparse, router, grep or resume
//! (`BENCH_LEN` its run of `a`s),
//! `BENCH_ITERS` the rounds (0 for the fixed cost), `BENCH_SRC` the file
//! tokenize splits and grep reads line by line. Prints the calls made.

#![allow(
    clippy::multiple_unsafe_ops_per_block,
    clippy::undocumented_unsafe_blocks,
    clippy::unwrap_used,
    clippy::cast_possible_truncation,
    clippy::cast_sign_loss,
    unreachable_pub
)]

use core::ptr;

use cg_pcre2_capi::code::*;
use cg_pcre2_capi::context::*;
use cg_pcre2_capi::jit::*;
use cg_pcre2_capi::matching::*;

const MULTILINE: u32 = 0x400;

fn compile(p: &[u8], o: u32) -> *mut Code {
    let (mut e, mut off) = (0i32, 0usize);
    let c = unsafe { pcre2_compile_8(p.as_ptr(), p.len(), o, &mut e, &mut off, ptr::null_mut()) };
    assert!(!c.is_null(), "{}", String::from_utf8_lossy(p));
    assert_eq!(unsafe { pcre2_jit_compile_8(c, 1) }, 0);
    c
}

/// Every match from the start, as preg_match_all and preg_replace_callback
/// walk them: the calls made.
fn all(c: *mut Code, s: &[u8], md: *mut MatchData, mc: *mut MatchContext) -> usize {
    let mut at = 0;
    let mut calls = 0;
    loop {
        calls += 1;
        let rc = unsafe { pcre2_jit_match_8(c, s.as_ptr(), s.len(), at, 0, md, mc) };
        if rc < 0 {
            return calls;
        }
        let ov = unsafe { core::slice::from_raw_parts(pcre2_get_ovector_pointer_8(md), 2) };
        at = if ov[1] == ov[0] { ov[1] + 1 } else { ov[1] };
        if at > s.len() {
            return calls;
        }
    }
}

#[test]
#[ignore = "for instruction counts: run with --release --ignored"]
fn bench_rows() {
    let env = |k: &str| std::env::var(k).unwrap_or_default();
    let iters: usize = env("BENCH_ITERS").parse().unwrap_or(1);
    let row = env("BENCH_ROW");
    let src = std::fs::read(env("BENCH_SRC")).unwrap_or_default();
    let mc = unsafe { pcre2_match_context_create_8(ptr::null_mut()) };
    let mut calls = 0usize;
    match row.as_str() {
        "template" | "tokenize" | "logparse" => {
            let tpl = b"<li class=\"{{ cls }}\">{{name}} - {{ price }} ({{qty}})</li>\n<p>Hello {{ user }}, you have {{ count }} items.</p>\n".repeat(40);
            let log: Vec<u8> = (0..5000)
                .flat_map(|i| format!("10.0.{}.{} - - [27/Oct/2026:10:{:02}:{:02} +0000] \"GET /api/v1/items/{i} HTTP/1.1\" {} {} \"-\" \"Mozilla/5.0\"\n", i % 256, i % 200, i % 60, i % 60, [200, 404, 500, 301][i % 4], i * 13 % 9000).into_bytes())
                .collect();
            let (p, o, s): (&[u8], u32, &[u8]) = match row.as_str() {
                "template" => (br"\{\{\s*(\w+)\s*\}\}", 0, &tpl),
                "tokenize" => (br"(\s+|[{}()\[\];,=>.$-])", 0, &src),
                _ => (
                    br#"^(\S+) \S+ \S+ \[([^\]]+)\] "(\S+) (\S+) [^"]*" (\d{3}) (\d+)"#,
                    MULTILINE,
                    &log,
                ),
            };
            let c = compile(p, o);
            let md = unsafe { pcre2_match_data_create_from_pattern_8(c, ptr::null_mut()) };
            for _ in 0..iters {
                calls += all(c, s, md, mc);
            }
        }
        "router" => {
            let mut codes = Vec::new();
            for r in [
                "users", "posts", "comments", "tags", "orders", "items", "carts", "invoices",
                "teams", "projects",
            ] {
                for p in [
                    format!("^/api/v1/{r}$"),
                    format!(r"^/api/v1/{r}/(?P<id>\d+)$"),
                    format!(r"^/api/v1/{r}/(?P<id>\d+)/edit$"),
                    format!(r"^/api/v1/{r}/(?P<id>\d+)/(?P<sub>[a-z]+)/(?P<sid>\d+)$"),
                    format!(r"^/{r}/(?P<slug>[a-z0-9-]+)$"),
                    format!(r"^/admin/{r}(?:/(?P<page>\d+))?$"),
                ] {
                    let c = compile(p.as_bytes(), 0);
                    codes.push((c, unsafe {
                        pcre2_match_data_create_from_pattern_8(c, ptr::null_mut())
                    }));
                }
            }
            let paths: Vec<String> = (0..2000)
                .map(|i| match i % 5 {
                    0 => format!("/api/v1/orders/{i}/items/{}", i * 7),
                    1 => format!("/teams/team-{i}"),
                    2 => format!("/admin/projects/{}", i % 40),
                    3 => format!("/static/js/app.{i}.js"),
                    _ => format!("/api/v1/users/{i}"),
                })
                .collect();
            for _ in 0..iters {
                for s in &paths {
                    for &(c, md) in &codes {
                        calls += 1;
                        if unsafe { pcre2_jit_match_8(c, s.as_ptr(), s.len(), 0, 0, md, mc) } >= 0 {
                            break;
                        }
                    }
                }
            }
        }
        "grep" => {
            let c = compile(br"EXPORT_SYMBOL(_GPL)?\(", 0);
            let md = unsafe { pcre2_match_data_create_from_pattern_8(c, ptr::null_mut()) };
            for _ in 0..iters {
                for line in src.split(|&b| b == b'\n') {
                    calls += 1;
                    let _ =
                        unsafe { pcre2_jit_match_8(c, line.as_ptr(), line.len(), 0, 0, md, mc) };
                }
            }
        }
        "resume" => {
            // Each try runs the whole run of `a`s to the `c`: the find code
            // gives the search back after its tries, and the matcher
            // searches again from the start.
            let c = compile(br"(a+)(b)", 0);
            let md = unsafe { pcre2_match_data_create_from_pattern_8(c, ptr::null_mut()) };
            let n: usize = env("BENCH_LEN").parse().unwrap_or(1000);
            let mut s = vec![b'a'; n];
            s.extend_from_slice(b"cb");
            for _ in 0..iters {
                calls += 1;
                let rc = unsafe { pcre2_jit_match_8(c, s.as_ptr(), s.len(), 0, 0, md, mc) };
                assert!(rc < 0);
            }
        }
        _ => panic!("BENCH_ROW: {row:?}"),
    }
    eprintln!("calls {calls}");
}
