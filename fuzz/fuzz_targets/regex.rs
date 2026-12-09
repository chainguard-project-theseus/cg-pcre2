//! The fuzz target: compile and match one input through `cg_pcre2::Regex`
//! with small limits (`cg_pcre2_fuzz::check` lists the properties).
//!
//! The mutator is grammar-aware (`cg_pcre2_fuzz::grammar`): it mutates the
//! pattern structurally and leaves the header, the subject and a share of
//! whole inputs to libFuzzer's byte mutator. Crossover splices a node of
//! one input's pattern into another's.
#![no_main]

use cg_pcre2_fuzz::MAX_LEN;
use cg_pcre2_fuzz::grammar::{self, Plan};
use libfuzzer_sys::{fuzz_crossover, fuzz_mutator, fuzz_target, fuzzer_mutate};

fuzz_target!(|data: &[u8]| cg_pcre2_fuzz::check(data));

fuzz_mutator!(|data: &mut [u8], size: usize, max_size: usize, seed: u32| {
    let max = max_size.min(MAX_LEN);
    match grammar::mutate(&data[..size], max, seed) {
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
    let got = grammar::crossover(data1, data2, max, seed).unwrap_or_else(|| {
        // No header to work with: the first input, as far as it fits.
        data1[..data1.len().min(max)].to_vec()
    });
    out[..got.len()].copy_from_slice(&got);
    got.len()
});
