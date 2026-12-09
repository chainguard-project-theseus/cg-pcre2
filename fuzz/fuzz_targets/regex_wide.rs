//! The 16/32-bit fuzz target (#216): compile and match one input through
//! `Regex<u16>` or `Regex<u32>` with small limits (`cg_pcre2_fuzz::wide`
//! has the input format and the properties).
//!
//! The mutator transcodes the pattern to UTF-8 and back around the
//! grammar-aware mutator (`cg_pcre2_fuzz::wide::mutate`), so wide patterns
//! are mutated structurally too; the header, the subject and a share of
//! whole inputs go to libFuzzer's byte mutator.
#![no_main]

use cg_pcre2_fuzz::MAX_LEN;
use cg_pcre2_fuzz::grammar::Plan;
use cg_pcre2_fuzz::wide;
use libfuzzer_sys::{fuzz_crossover, fuzz_mutator, fuzz_target, fuzzer_mutate};

fuzz_target!(|data: &[u8]| wide::check(data));

fuzz_mutator!(|data: &mut [u8], size: usize, max_size: usize, seed: u32| {
    let max = max_size.min(MAX_LEN);
    match wide::mutate(&data[..size], max, seed) {
        Plan::Bytes => fuzzer_mutate(data, size, max_size),
        Plan::Subject(at) => {
            // `mutate` checked that the subject is not empty and that the
            // input can grow.
            let mut subject = data[at..size].to_vec();
            let room = max - at;
            subject.resize(room, 0);
            let n = fuzzer_mutate(&mut subject, size - at, room);
            data[at..at + n].copy_from_slice(&subject[..n]);
            at + n
        }
        Plan::Input(out) => {
            data[..out.len()].copy_from_slice(&out);
            out.len()
        }
    }
});

fuzz_crossover!(|data1: &[u8], data2: &[u8], out: &mut [u8], seed: u32| {
    let max = out.len().min(MAX_LEN);
    let got = wide::crossover(data1, data2, max, seed).unwrap_or_else(|| {
        // Nothing to splice: the first input, as far as it fits.
        data1[..data1.len().min(max)].to_vec()
    });
    out[..got.len()].copy_from_slice(&got);
    got.len()
});
