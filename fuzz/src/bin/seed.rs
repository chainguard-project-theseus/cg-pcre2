//! `seed DIR`: writes the seed corpus (`cg_pcre2_fuzz::seed`) into DIR, one
//! file per input. `seed --wide DIR` writes the `regex_wide` target's
//! (`cg_pcre2_fuzz::wide::seeds`).
#![forbid(unsafe_code)]

use std::process::ExitCode;

fn main() -> ExitCode {
    let mut args = std::env::args_os().skip(1).peekable();
    let wide = args.next_if(|a| a == "--wide").is_some();
    let Some(dir) = args.next() else {
        eprintln!("usage: seed [--wide] DIR");
        return ExitCode::FAILURE;
    };
    let dir = std::path::PathBuf::from(dir);
    if let Err(e) = std::fs::create_dir_all(&dir) {
        eprintln!("seed: {}: {e}", dir.display());
        return ExitCode::FAILURE;
    }
    let seeds = if wide {
        cg_pcre2_fuzz::wide::seeds()
    } else {
        cg_pcre2_fuzz::seed::all()
    };
    for (i, s) in seeds.iter().enumerate() {
        let path = dir.join(format!("seed-{i:06}"));
        if let Err(e) = std::fs::write(&path, s) {
            eprintln!("seed: {}: {e}", path.display());
            return ExitCode::FAILURE;
        }
    }
    println!("seed: {} inputs in {}", seeds.len(), dir.display());
    ExitCode::SUCCESS
}
