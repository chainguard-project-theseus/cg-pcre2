//! Writes `build_id.rs` in `OUT_DIR`: an FNV-1a hash of the sources of the crates
//! whose code decides what a compile reports (this one, cg-pcre2-syntax
//! and cg-pcre2-unicode) and of this crate's enabled features. A
//! serialized stream records the build that wrote it, and a decode trusts
//! the facts it stores only from the same build (`serialize::build_id`,
//! ABI-002): any other build recompiles them.

use std::fs;
use std::path::{Path, PathBuf};

const FNV_OFFSET: u64 = 0xcbf2_9ce4_8422_2325;
const FNV_PRIME: u64 = 0x100_0000_01b3;

fn fnv(h: &mut u64, bytes: &[u8]) {
    for &b in bytes {
        *h = (*h ^ u64::from(b)).wrapping_mul(FNV_PRIME);
    }
}

/// Every file under `dir`, sorted, so the hash does not depend on the
/// order the file system lists them in.
fn files(dir: &Path, out: &mut Vec<PathBuf>) {
    let Ok(rd) = fs::read_dir(dir) else {
        return;
    };
    for e in rd.flatten() {
        let p = e.path();
        if p.is_dir() {
            files(&p, out);
        } else {
            out.push(p);
        }
    }
}

fn main() {
    let here = PathBuf::from(std::env::var_os("CARGO_MANIFEST_DIR").unwrap_or_default());
    let mut h = FNV_OFFSET;
    for (name, dir) in [
        ("cg-pcre2", here.join("src")),
        ("cg-pcre2-syntax", here.join("../cg-pcre2-syntax/src")),
        ("cg-pcre2-unicode", here.join("../cg-pcre2-unicode/src")),
    ] {
        println!("cargo:rerun-if-changed={}", dir.display());
        let mut all = Vec::new();
        files(&dir, &mut all);
        all.sort();
        for f in all {
            let rel = f.strip_prefix(&dir).unwrap_or(&f);
            fnv(&mut h, name.as_bytes());
            fnv(&mut h, rel.to_string_lossy().as_bytes());
            fnv(&mut h, &fs::read(&f).unwrap_or_default());
        }
    }
    let mut features: Vec<String> = std::env::vars()
        .map(|(k, _)| k)
        .filter(|k| k.starts_with("CARGO_FEATURE_"))
        .collect();
    features.sort();
    for f in features {
        fnv(&mut h, f.as_bytes());
    }
    fnv(
        &mut h,
        std::env::var("CARGO_PKG_VERSION")
            .unwrap_or_default()
            .as_bytes(),
    );
    let out = PathBuf::from(std::env::var_os("OUT_DIR").unwrap_or_default());
    if let Err(e) = fs::write(out.join("build_id.rs"), format!("{h:#018x}_u64\n")) {
        eprintln!("cannot write build_id.rs: {e}");
        std::process::exit(1);
    }
}
