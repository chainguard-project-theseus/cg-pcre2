//! Runs upstream's testinput 1, 2, 4 and 5 against `cg_pcre2::Regex` and
//! prints `testinputN: P/T` per file (issue #22). It fails only if a file
//! does not parse; the counts are informational until a ratchet is decided.
//!
//! `CG_PCRE2_TESTDATA_VERBOSE=1` also prints every failing case.
#![forbid(unsafe_code)]

use std::process::ExitCode;

/// The files whose match results the runner covers.
const FILES: [u32; 4] = [1, 2, 4, 5];

fn main() -> ExitCode {
    let verbose = std::env::var_os("CG_PCRE2_TESTDATA_VERBOSE").is_some_and(|v| v != "0");
    let mut ok = true;
    for n in FILES {
        let file = match cg_pcre2_testdata::load(n) {
            Ok(file) => file,
            Err(e) => {
                println!("FAIL testinput{n}: {e}");
                ok = false;
                continue;
            }
        };
        for e in &file.errors {
            println!("FAIL {}: parse error at {e}", file.name);
            ok = false;
        }
        let report = cg_pcre2_testdata::run(&file);
        println!("{}: {}/{}", report.name, report.passed(), report.total());
        for (reason, count) in report.skipped() {
            println!("SKIP {} {reason} ({count} cases)", report.name);
        }
        if verbose {
            for (line, why) in report.failures() {
                println!("  {}:{line}: {why}", report.name);
            }
        }
    }
    if ok {
        ExitCode::SUCCESS
    } else {
        ExitCode::FAILURE
    }
}
