//! Native code for the linear engine's one-pass tables (the JIT, design
//! 4.7, verus/theorems/JIT1.md).
//!
//! A one-pass table ([`OnePass`]) is lowered ([`lower`]) to a small
//! architecture-neutral program ([`Program`]): one [`Block`] per table
//! state, each a fixed sequence of OP1's frozen operations
//! (verus/theorems/OP1.md): `run`, `step`, `record`, `dead`, `looks`,
//! `save`, `advance` and `end`. [`interpret`] is the program's meaning, the
//! one every encoder is tested against, and it answers as
//! [`OnePass::search`] does for a lowered table. A dense DFA's forward
//! table lowers to the same program (`lower_dense`, verus/theorems/DN1.md).
//!
//! An encoder ([`a64`]) turns a program into machine code that follows one
//! ABI ([`Entry`]). The anchored code comes from `emit::encode`, which
//! proves, for every well-formed program, that it is memory safe and
//! returns within linear steps (the certificate of [`check`]: JS1, JS2) and
//! answers as the program (JS3), which answers as the table (JS4,
//! verus/theorems/JIT1.md); [`Encoded`] carries that proof. Find code
//! comes from `emit::encode_find`, which proves the same of every
//! well-formed program's unanchored driver (JF1), and [`EncodedFind`]
//! carries that proof. [`check_program`] and [`check_find_program`] decode
//! and check the code too, as the tests' oracles. This crate has no
//! `unsafe`, so the C API maps an [`Encoded`] or an [`EncodedFind`], with
//! no check at runtime, and calls it ([`Mapper`], [`Native`]).
//!
//! Verified: `lower` and `interpret` are total, index only in bounds, and
//! `lower`'s program is well formed ([`Program::wf`]: every edge names a
//! block); the encoder is total, and each branch it records holds the offset
//! of a label placed inside the code, and what a pattern can put in its
//! words, anchored and find programs alike (JS7, `templates`); the
//! checker's decoder and certificate; the emitter's JS1, JS2 and JS3 for
//! every program, and the find emitter's; the code the mapper is given
//! (`onepass_code`, `find_code`), whose `Program::wf` preconditions
//! `lower`'s ensures discharge; `lower`'s JS4. Trusted (S-jit-2): what
//! each instruction does, the model `check::step` and [`lanes`] give it.
//!
//! The backtracking JIT's first layer is here too:
//! [`btenc`] encodes a VM program, one template per instruction, and
//! [`btcheck`] is the checker's profile for that code (JS1, JS2 over the
//! same decoder and model, `check::decode_bt`; verus/theorems/JIT1.md
//! statement 10), and [`check_bt_program`] certifies the code and
//! checks it against the templates rebuilt from the program (`btsim`,
//! `btvalidate`: JS3's checker side, statement 11), in tests. [`btemit`]
//! builds the code the C API maps, proving what the checker would
//! establish, and [`btcall`] states what a native attempt answers and its
//! proof (JS3', statements 13 and 14); [`Mapper::map_bt`] has the C API
//! map the code, which `vm::bt` runs in front of the VM.

// Every `as` cast below is of a value Verus proves in range (a state below
// `MAX_STATES`, a class below 256, a slot below `SLOTS`).
#![allow(clippy::cast_possible_truncation)]
// The verified code is written in the forms Verus specifies: `Vec` (whose
// view the contracts name) over slices, `match` over `if let`, `?` and
// `Option::map`, `len() == 0` over `is_empty`.
#![allow(
    clippy::ptr_arg,
    clippy::len_zero,
    clippy::type_complexity,
    clippy::single_match,
    clippy::manual_map,
    clippy::question_mark
)]

use std::fmt::Debug;
use std::sync::OnceLock;
use std::sync::atomic::{AtomicU32, AtomicU64, Ordering};

use vstd::prelude::*;

use super::onepass::{self, DEAD, MAX_STATES, OnePass, looks_hold, record};
use super::{Built, Linear, dense};
use crate::options::UNSET;

pub mod a64;
mod btaccept;
mod btanchor;
pub mod btcall;
mod btcert;
pub(crate) mod btchain;
pub mod btcheck;
mod btcond;
mod btcondr;
mod btcount;
mod btcrlf;
mod btcut;
mod btemit;
pub mod btenc;
mod btfoldu;
mod btgroup;
mod btlink;
mod btlook;
pub(crate) mod btlookn;
pub mod btlowered;
pub(crate) mod btnapl;
pub(crate) mod btnapla;
mod btnaplg;
mod btnarrow;
mod btnative;
mod btnl;
pub(crate) mod btnlrep;
mod btnlru;
pub(crate) mod btnlu;
mod btnlu2;
pub(crate) mod btprop;
mod btpropw;
mod btpropwr;
mod btreccert;
mod btrecrun;
pub(crate) mod btrecurse;
mod btref;
mod btrefi;
mod btreflisti;
mod btrefw;
mod btrep;
pub(crate) mod btreplit;
mod btrun;
pub(crate) mod btscope;
pub(crate) mod btscs;
mod btsim;
mod btskip;
pub(crate) mod btskipn;
mod btsr;
mod btsru;
pub(crate) mod btstateless;
#[cfg(test)]
mod bttests;
pub mod btutf;
mod btutf_ctx;
pub(crate) mod btutf_mark;
mod btutf_napl;
mod btutf_rec;
mod btutf_scs;
mod btutf_scsb;
mod btutf_scsc;
mod btutf_verbn;
mod btutf_vlb;
pub(crate) mod btutfg;
pub(crate) mod btvalidate;
mod btverb;
mod btview;
pub(crate) mod btvlb;
pub(crate) mod btvlbu;
mod btvscan;
mod btwany;
pub(crate) mod btwide;
pub(crate) mod btxg;
pub(crate) mod btxgrep;
pub mod check;
mod dispatch;
mod emit;
mod fsim;
#[cfg(test)]
mod golden;
pub mod lanes;
pub mod op;
mod refine;
pub mod scalar;
mod sim;
pub mod spec;
pub mod templates;
#[cfg(test)]
mod tests;
mod validate;
mod vsim;

#[cfg(verus_keep_ghost)]
pub use btvalidate::bt_program_code;
pub use btvalidate::{BtLayout, check_bt_program};
#[cfg(verus_keep_ghost)]
pub(crate) use btview::{words_xwd, xwd};
pub use validate::{check_find_program, check_program};
#[cfg(verus_keep_ghost)]
pub use validate::{find_program_code, program_code, x64_find_program_code, x64_program_code};

verus! {

/// `^` / `\A` (start of subject).
pub const LOOK_START: u8 = 1;
/// `\z` (end of subject).
pub const LOOK_END: u8 = 2;
/// Multiline `^` (after the newline unit).
pub const LOOK_START_LINE: u8 = 4;
/// Multiline `$` (before the newline unit).
pub const LOOK_END_LINE: u8 = 8;
/// `\b` (ASCII word units, [`CODE_DATA`]).
pub const LOOK_WORD: u8 = 16;
/// `\B`.
pub const LOOK_NOT_WORD: u8 = 32;

/// The slot arrays of a program of at most 8 groups ([`Program::width`]):
/// its code stores below 16, as `onepass::SLOTS`.
pub const SLOTS: usize = 16;

/// The slot arrays of a program of 9 to 16 groups ([`Program::width`]), as
/// `onepass::WIDE`: its code stores below 32. The save masks are `u32`.
pub const WIDE: usize = 32;

/// A match recorded at a position: the path's slots, with `saves` (bit
/// `k`: slot `k`) set to the position, when `looks` hold there.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
#[verifier::allow(autoderive_clone_without_spec)]
pub struct Record {
    /// The looks that must hold at the position.
    pub looks: u8,
    /// The slots that get the position.
    pub saves: u32,
}

/// What a step on a class does after the state's record.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
#[verifier::allow(autoderive_clone_without_spec)]
pub enum Edge {
    /// The search ends with the last match (OP1 `dead`).
    Stop,
    /// If `wins` and this step recorded a match, the search ends with it
    /// (`match_wins`); else, when `looks` hold at the position (OP1
    /// `looks`), the path's `saves` slots get the position (`save`) and
    /// the search goes on at the next position in block `to` (`advance`);
    /// when they do not, it ends with the last match.
    Go {
        /// The looks that must hold.
        looks: u8,
        /// The path slots that get the position.
        saves: u32,
        /// A match this step recorded ends the search.
        wins: bool,
        /// The next block.
        to: u32,
    },
}

/// One table state's code.
#[derive(Clone, Debug, PartialEq, Eq)]
#[verifier::allow(autoderive_clone_without_spec)]
pub struct Block {
    /// The classes that come back to this block with no effect: scanned
    /// over before the step (OP1 `run`).
    pub run: Vec<u8>,
    /// The match recorded at each step, before the edge (OP1 `record`).
    pub record: Option<Record>,
    /// The edges for the classes listed; every other class takes
    /// `default` (OP1 `step`).
    pub arms: Vec<(Vec<u8>, Edge)>,
    /// The edge for every class no arm lists.
    pub default: Edge,
    /// The match recorded at the end of the subject (OP1 `end`).
    pub end: Option<Record>,
}

/// A lowered one-pass table.
#[derive(Clone, Debug, PartialEq, Eq)]
#[verifier::allow(autoderive_clone_without_spec)]
pub struct Program {
    /// The class of each unit.
    pub classes: [u8; 256],
    /// The blocks; block 0 is the dead state's (it stops).
    pub blocks: Vec<Block>,
    /// The block a search starts in.
    pub start: u32,
    /// The slots a record writes (`2 * groups`, at most [`WIDE`]).
    pub slots: u8,
    /// The newline the line looks test.
    pub newline: u8,
}

/// `e` names a block below `n`, if any.
pub open spec fn edge_wf(e: Edge, n: int) -> bool {
    match e {
        Edge::Go { to, .. } => (to as int) < n,
        Edge::Stop => true,
    }
}

/// Every edge of `b` names a block below `n`.
pub open spec fn block_wf(b: Block, n: int) -> bool {
    &&& edge_wf(b.default, n)
    &&& forall|j: int| 0 <= j < b.arms@.len() ==> edge_wf(#[trigger] b.arms@[j].1, n)
}

impl Program {
    /// The program's slot arrays: [`SLOTS`] for a program that records at
    /// most that many, else [`WIDE`]. Its code stores only below it
    /// (`check::cert`), so a program of at most 8 groups keeps the
    /// 16-slot arrays and code it always had.
    pub open spec fn width_spec(&self) -> u32 {
        if self.slots as int <= SLOTS {
            16u32
        } else {
            32u32
        }
    }

    /// The slots below [`Program::width_spec`], as a mask.
    pub open spec fn wmask_spec(&self) -> u32 {
        if self.slots as int <= SLOTS {
            0xFFFFu32
        } else {
            0xFFFF_FFFFu32
        }
    }

    /// [`Program::wmask_spec`], computed.
    pub fn wmask(&self) -> (r: u32)
        ensures
            r == self.wmask_spec(),
    {
        if self.slots as usize <= SLOTS {
            0xFFFF
        } else {
            0xFFFF_FFFF
        }
    }

    /// [`Program::width_spec`], computed as a `u32`.
    pub fn width32(&self) -> (r: u32)
        ensures
            r == self.width_spec(),
            r <= 32,
    {
        if self.slots as usize <= SLOTS {
            16
        } else {
            32
        }
    }

    /// [`Program::width_spec`], computed.
    pub fn width(&self) -> (r: usize)
        ensures
            r == self.width_spec(),
    {
        if self.slots as usize <= SLOTS {
            SLOTS
        } else {
            WIDE
        }
    }

    /// Well formed: the start and every edge name a block, and a record
    /// writes at most [`WIDE`] slots.
    pub open spec fn wf(&self) -> bool {
        &&& self.slots as int <= WIDE
        &&& (self.start as int) < self.blocks@.len()
        &&& forall|i: int| 0 <= i < self.blocks@.len() ==> block_wf(#[trigger] self.blocks@[i], self.blocks@.len() as int)
    }
}

/// `c` is in `v`.
fn has(v: &Vec<u8>, c: u8) -> (r: bool)
    ensures
        r == v@.contains(c),
{
    let mut i: usize = 0;
    while i < v.len()
        invariant
            i <= v@.len(),
            forall|j: int| 0 <= j < i ==> v@[j] != c,
        decreases v@.len() - i,
    {
        if v[i] == c {
            assert(v@[i as int] == c);
            return true;
        }
        i += 1;
    }
    assert(!v@.contains(c));
    false
}

impl Block {
    /// The edge class `c` takes.
    // Read by `interpret`, which only tests and `check_native` call.
    #[cfg_attr(not(any(test, feature = "test-util")), allow(dead_code))]
    pub(crate) fn edge(&self, c: u8) -> (r: Edge)
        ensures
            forall|n: int| block_wf(*self, n) ==> edge_wf(r, n),
            r == spec::edge_spec(*self, c),
    {
        let mut i: usize = 0;
        while i < self.arms.len()
            invariant
                i <= self.arms@.len(),
                spec::edge_from(*self, c, i as int) == spec::edge_spec(*self, c),
            decreases self.arms@.len() - i,
        {
            if has(&self.arms[i].0, c) {
                let e = self.arms[i].1;
                assert(e == self.arms@[i as int].1);
                return e;
            }
            i += 1;
        }
        self.default
    }
}

/// The path slots `saves` names get `at`.
#[cfg_attr(not(any(test, feature = "test-util")), allow(dead_code))]
fn save<const N: usize>(path: &mut [usize; N], saves: u32, at: usize)
    requires
        N <= WIDE,
    ensures
        forall|j: int| 0 <= j < N ==> #[trigger] final(path)[j] == old(path)[j] || final(path)[j] == at,
        final(path)@ == onepass::save_spec(old(path)@, saves, at),
{
    onepass::save(path, saves, at);
}

/// The program's search anchored at `at` in `subject`: the match's end,
/// with its slots in `out` (all [`UNSET`] on entry), as
/// [`OnePass::search`] for the table `p` was lowered from.
// Only tests and `check_native` call it; it is the meaning `ir_search` states.
#[cfg_attr(not(any(test, feature = "test-util")), allow(dead_code))]
pub(crate) fn interpret<const N: usize>(p: &Program, subject: &[u8], at: usize, out: &mut [usize; N]) -> (r: Option<usize>)
    requires
        p.wf(),
        N == p.width_spec(),
        at <= subject@.len(),
        forall|j: int| 0 <= j < N ==> old(out)[j] == UNSET,
    ensures
        r matches Some(e) ==> at <= e <= subject@.len(),
        spec::ir_search(*p, subject@, at as int, old(out)@) == Some((r, final(out)@)),
{
    let len = subject.len();
    let n = p.slots as usize;
    let mut path = [UNSET; N];
    let mut found: Option<usize> = None;
    let mut b = p.start as usize;
    let mut pos = at;
    let ghost s = subject@;
    let ghost st0 = spec::ir_start(*p, at as int, old(out)@);
    proof {
        assert(path@ =~= st0.path);
        spec::lemma_fuel_enough(*p, s, st0);
    }
    let ghost want = spec::ir_search(*p, s, at as int, old(out)@);
    loop
        invariant
            p.wf(),
            b < p.blocks@.len(),
            at <= pos <= len,
            len == subject@.len(),
            s == subject@,
            n == p.slots as usize,
            n <= N,
            N <= WIDE,
            found matches Some(e) ==> at <= e <= len,
            want is Some,
            want == spec::ir_search(*p, s, at as int, old(out)@),
            spec::ir_run(
                *p,
                s,
                spec::IrState { b: b as int, pos: pos as int, path: path@, found, out: out@ },
                (len - pos + 1) as nat,
            ) == want,
        decreases len - pos,
    {
        let blk = &p.blocks[b];
        assert(block_wf(*blk, p.blocks@.len() as int));
        let ghost p0 = pos;
        let ghost st = spec::IrState { b: b as int, pos: pos as int, path: path@, found, out: out@ };
        proof {
            spec::lemma_run_end(*p, *blk, s, pos as int);
        }
        while pos < len && has(&blk.run, p.classes[subject[pos] as usize])
            invariant
                p0 <= pos,
                at <= pos <= len,
                len == subject@.len(),
                s == subject@,
                spec::run_end(*p, *blk, s, p0 as int) == spec::run_end(*p, *blk, s, pos as int),
            decreases len - pos,
        {
            pos += 1;
        }
        assert(pos as int == spec::run_end(*p, *blk, s, p0 as int));
        if pos >= len {
            if let Some(r) = blk.end {
                if looks_hold(r.looks, subject, len, p.newline) {
                    record(&path, n, r.saves, len, out);
                    found = Some(len);
                }
            }
            return found;
        }
        let c = p.classes[subject[pos] as usize];
        let mut recorded = false;
        if let Some(r) = blk.record {
            if looks_hold(r.looks, subject, pos, p.newline) {
                record(&path, n, r.saves, pos, out);
                found = Some(pos);
                recorded = true;
            }
        }
        match blk.edge(c) {
            Edge::Stop => {
                return found;
            },
            Edge::Go { looks, saves, wins, to } => {
                if wins && recorded {
                    return found;
                }
                if looks != 0 && !looks_hold(looks, subject, pos, p.newline) {
                    return found;
                }
                save(&mut path, saves, pos);
                pos += 1;
                b = to as usize;
                proof {
                    spec::lemma_edge_wf(*blk, c, 0, p.blocks@.len() as int);
                    let next = spec::IrState { b: b as int, pos: pos as int, path: path@, found, out: out@ };
                    spec::lemma_fuel_enough(*p, s, next);
                    spec::lemma_fuel_mono(*p, s, next, (len - pos + 1) as nat, (len - p0) as nat);
                }
            },
        }
    }
}

/// Unit `u`'s class is in `b.run` (`stay`), or is not (`!stay`).
pub open spec fn inside(p: Program, b: Block, stay: bool, u: int) -> bool {
    b.run@.contains(p.classes@[u]) == stay
}

/// The byte ranges (first, last), in order, of the units whose class is in
/// `b.run` (`stay`) or is not (`!stay`): a run's units and the units that
/// leave it, for the encoders' vector scans. A unit is in a range exactly
/// when it is [`inside`].
pub fn run_ranges(p: &Program, b: &Block, stay: bool) -> (r: Vec<(u8, u8)>)
    ensures
        forall|j: int| 0 <= j < r@.len() ==> #[trigger] r@[j].0 <= r@[j].1,
        forall|j: int, k: int| 0 <= j < k < r@.len() ==> #[trigger] r@[j].1 < #[trigger] r@[k].0,
        forall|u: int|
            0 <= u < 256 ==> (#[trigger] inside(*p, *b, stay, u) <==> exists|j: int|
                0 <= j < r@.len() && r@[j].0 <= u <= #[trigger] r@[j].1),
{
    // One flag per class value, so that each unit's test is one load.
    let mut inrun = [false; 256];
    let mut j: usize = 0;
    while j < b.run.len()
        invariant
            j <= b.run@.len(),
            forall|c: int| 0 <= c < 256 ==> (inrun@[c] <==> exists|i: int| 0 <= i < j && #[trigger] b.run@[i] == c as u8),
        decreases b.run@.len() - j,
    {
        inrun[b.run[j] as usize] = true;
        j += 1;
    }
    assert forall|c: int| 0 <= c < 256 implies (inrun@[c] <==> b.run@.contains(c as u8)) by {
        if b.run@.contains(c as u8) {
            let i = choose|i: int| 0 <= i < b.run@.len() && b.run@[i] == c as u8;
            assert(b.run@[i] == c as u8);
        }
    }
    let mut out: Vec<(u8, u8)> = Vec::new();
    let mut open = false;
    let mut first: u8 = 0;
    let mut u: usize = 0;
    while u < 256
        invariant
            u <= 256,
            open ==> first < u,
            forall|c: int| 0 <= c < 256 ==> (inrun@[c] <==> b.run@.contains(c as u8)),
            forall|j: int| 0 <= j < out@.len() ==> #[trigger] out@[j].0 <= out@[j].1 && (out@[j].1 as int) < u,
            forall|j: int| 0 <= j < out@.len() && open ==> (#[trigger] out@[j].1) < first,
            forall|j: int, k: int| 0 <= j < k < out@.len() ==> #[trigger] out@[j].1 < #[trigger] out@[k].0,
            open ==> forall|v: int| first <= v < u ==> inside(*p, *b, stay, v),
            forall|v: int|
                0 <= v < u ==> (#[trigger] inside(*p, *b, stay, v) <==> (open && first <= v) || exists|j: int|
                    0 <= j < out@.len() && out@[j].0 <= v <= #[trigger] out@[j].1),
        decreases 256 - u,
    {
        let ins = inrun[p.classes[u] as usize] == stay;
        assert(ins == inside(*p, *b, stay, u as int)) by {
            assert(p.classes@[u as int] as int == (p.classes@[u as int] as int as u8) as int);
        }
        let ghost o0 = out@;
        if ins && !open {
            open = true;
            first = u as u8;
            assert forall|j: int| 0 <= j < out@.len() implies (#[trigger] out@[j].1) < first by {
                assert(out@[j].0 <= out@[j].1 && (out@[j].1 as int) < u);
            }
        } else if !ins && open {
            open = false;
            out.push((first, (u - 1) as u8));
            assert(out@[out@.len() - 1] == (first, (u - 1) as u8));
            assert forall|v: int| 0 <= v < u implies (inside(*p, *b, stay, v) <==> exists|j: int|
                0 <= j < out@.len() && out@[j].0 <= v <= #[trigger] out@[j].1) by {
                if first <= v {
                    assert(out@[out@.len() - 1].0 <= v <= out@[out@.len() - 1].1);
                } else if inside(*p, *b, stay, v) {
                    let j = choose|j: int| 0 <= j < o0.len() && o0[j].0 <= v <= #[trigger] o0[j].1;
                    assert(out@[j] == o0[j]);
                } else {
                    assert forall|j: int| 0 <= j < out@.len() implies !(out@[j].0 <= v <= #[trigger] out@[j].1) by {
                        if j < o0.len() {
                            assert(out@[j] == o0[j]);
                            assert(!(o0[j].0 <= v <= o0[j].1));
                        }
                    }
                }
            }
        }
        u += 1;
    }
    if open {
        let ghost o0 = out@;
        out.push((first, 255));
        assert forall|v: int| 0 <= v < 256 implies (inside(*p, *b, stay, v) <==> exists|j: int|
            0 <= j < out@.len() && out@[j].0 <= v <= #[trigger] out@[j].1) by {
            if first <= v {
                assert(out@[out@.len() - 1].0 <= v <= out@[out@.len() - 1].1);
            } else if inside(*p, *b, stay, v) {
                let j = choose|j: int| 0 <= j < o0.len() && o0[j].0 <= v <= #[trigger] o0[j].1;
                assert(out@[j] == o0[j]);
            } else {
                assert forall|j: int| 0 <= j < out@.len() implies !(out@[j].0 <= v <= #[trigger] out@[j].1) by {
                    if j < o0.len() {
                        assert(out@[j] == o0[j]);
                        assert(!(o0[j].0 <= v <= o0[j].1));
                    }
                }
            }
        }
    }
    out
}

/// The edge of transition `t` (OP1's `dead` for the dead state).
fn edge_of(t: onepass::Trans) -> (r: Edge)
    ensures
        r == (if t.state == DEAD { Edge::Stop } else { Edge::Go { looks: t.looks, saves: t.slots, wins: t.match_wins, to: t.state } }),
{
    if t.state == DEAD {
        Edge::Stop
    } else {
        Edge::Go { looks: t.looks, saves: t.slots, wins: t.match_wins, to: t.state }
    }
}

/// `a` and `b` are the same edge.
fn same_edge(a: Edge, b: Edge) -> (r: bool)
    ensures
        r == (a == b),
{
    match (a, b) {
        (Edge::Stop, Edge::Stop) => true,
        (Edge::Go { looks: l1, saves: s1, wins: w1, to: t1 }, Edge::Go { looks: l2, saves: s2, wins: w2, to: t2 }) => l1
            == l2 && s1 == s2 && w1 == w2 && t1 == t2,
        _ => false,
    }
}

/// `t`'s transition into the table: its state is below `states`.
fn into_table(t: onepass::Trans, states: usize) -> (r: bool)
    ensures
        r == ((t.state as int) < states),
{
    (t.state as usize) < states
}

/// The row index of class `c` of state `s`.
proof fn lemma_cell(s: int, c: int, stride: int, states: int)
    requires
        0 <= s < states,
        0 <= c < stride,
    ensures
        0 <= s * stride + c < states * stride,
        s * stride + stride <= states * stride,
{
    assert(s * stride + c < states * stride) by (nonlinear_arith)
        requires
            0 <= s < states,
            0 <= c < stride,
    ;
    assert(s * stride + stride <= states * stride) by (nonlinear_arith)
        requires
            0 <= s < states,
            0 <= stride,
    ;
}

/// The distinct edges of `edges`, in the order they first appear.
fn distinct_edges(edges: &Vec<Edge>, Ghost(states): Ghost<int>) -> (r: Vec<Edge>)
    requires
        forall|c: int| 0 <= c < edges@.len() ==> edge_wf(#[trigger] edges@[c], states),
    ensures
        forall|j: int| 0 <= j < r@.len() ==> edge_wf(#[trigger] r@[j], states),
        forall|c: int| 0 <= c < edges@.len() ==> r@.contains(#[trigger] edges@[c]),
        edges@.len() > 0 ==> r@.len() > 0,
{
    let mut distinct: Vec<Edge> = Vec::with_capacity(edges.len());
    let mut c: usize = 0;
    while c < edges.len()
        invariant
            c <= edges@.len(),
            forall|c: int| 0 <= c < edges@.len() ==> edge_wf(#[trigger] edges@[c], states),
            forall|j: int| 0 <= j < distinct@.len() ==> edge_wf(#[trigger] distinct@[j], states),
            forall|x: int| 0 <= x < c ==> distinct@.contains(#[trigger] edges@[x]),
            c > 0 ==> distinct@.len() > 0,
        decreases edges@.len() - c,
    {
        let e = edges[c];
        let mut j: usize = 0;
        let mut seen = false;
        while j < distinct.len()
            invariant
                j <= distinct@.len(),
                seen ==> distinct@.contains(e),
            decreases distinct@.len() - j,
        {
            if same_edge(distinct[j], e) {
                seen = true;
            }
            j += 1;
        }
        let ghost before = distinct@;
        if !seen || distinct.len() == 0 {
            distinct.push(e);
        }
        proof {
            assert forall|x: int| 0 <= x < c + 1 implies distinct@.contains(#[trigger] edges@[x]) by {
                if x < c {
                    let k = choose|k: int| 0 <= k < before.len() && before[k] == edges@[x];
                    assert(distinct@[k] == edges@[x]);
                } else if !seen || before.len() == 0 {
                    assert(distinct@[before.len() as int] == e);
                } else {
                    let k = choose|k: int| 0 <= k < before.len() && before[k] == e;
                    assert(distinct@[k] == e);
                }
            }
        }
        c += 1;
    }
    distinct
}

/// The classes (below 256) whose edge is `e`.
fn classes_of(edges: &Vec<Edge>, e: Edge) -> (r: Vec<u8>)
    requires
        edges@.len() <= 256,
    ensures
        forall|x: u8| r@.contains(x) <==> ((x as int) < edges@.len() && edges@[x as int] == e),
{
    let mut classes: Vec<u8> = Vec::with_capacity(edges.len());
    let mut c: usize = 0;
    while c < edges.len()
        invariant
            c <= edges@.len() <= 256,
            forall|x: u8| classes@.contains(x) <==> ((x as int) < c && edges@[x as int] == e),
        decreases edges@.len() - c,
    {
        let ghost before = classes@;
        if same_edge(edges[c], e) {
            classes.push(c as u8);
        }
        proof {
            assert forall|x: u8| classes@.contains(x) <==> ((x as int) < c + 1 && edges@[x as int] == e) by {
                if (x as int) == c && edges@[x as int] == e {
                    assert(classes@[before.len() as int] == x);
                }
                if classes@.contains(x) {
                    let k = choose|k: int| 0 <= k < classes@.len() && classes@[k] == x;
                    if k < before.len() {
                        assert(before[k] == x);
                        assert(before.contains(x));
                    }
                }
                if before.contains(x) {
                    let k = choose|k: int| 0 <= k < before.len() && before[k] == x;
                    assert(classes@[k] == x);
                }
            }
        }
        c += 1;
    }
    classes
}

/// How many classes (below 256) have the edge `e`: [`classes_of`]'s
/// length, without the list.
fn count_of(edges: &Vec<Edge>, e: Edge) -> (r: usize)
    requires
        edges@.len() <= 256,
    ensures
        r <= 256,
{
    let mut n: usize = 0;
    let mut c: usize = 0;
    while c < edges.len()
        invariant
            n <= c <= edges@.len() <= 256,
        decreases edges@.len() - c,
    {
        if same_edge(edges[c], e) {
            n += 1;
        }
        c += 1;
    }
    n
}

/// A state's row as arms and a default: the classes grouped by edge, in
/// the order they first appear, the largest group (the first such) being
/// the default. An arm lists exactly the classes whose edge is its own, and
/// a class no arm lists has the default's.
fn group(edges: &Vec<Edge>, Ghost(states): Ghost<int>) -> (r: Option<(Vec<(Vec<u8>, Edge)>, Edge)>)
    requires
        edges@.len() <= 256,
        forall|c: int| 0 <= c < edges@.len() ==> edge_wf(#[trigger] edges@[c], states),
    ensures
        r is Some ==> grouped(r->Some_0.0@, r->Some_0.1, edges@, states),
{
    let distinct = distinct_edges(edges, Ghost(states));
    if distinct.len() == 0 {
        return None;
    }
    let mut big: usize = 0;
    let mut most: usize = 0;
    let mut g: usize = 0;
    while g < distinct.len()
        invariant
            g <= distinct@.len(),
            big < distinct@.len(),
            edges@.len() <= 256,
        decreases distinct@.len() - g,
    {
        let k = count_of(edges, distinct[g]);
        if k > most {
            most = k;
            big = g;
        }
        g += 1;
    }
    let mut arms: Vec<(Vec<u8>, Edge)> = Vec::with_capacity(distinct.len());
    // Where each distinct edge but the default's is among the arms.
    let ghost mut at: Seq<int> = Seq::empty();
    let mut g: usize = 0;
    while g < distinct.len()
        invariant
            g <= distinct@.len(),
            big < distinct@.len(),
            edges@.len() <= 256,
            forall|j: int| 0 <= j < distinct@.len() ==> edge_wf(#[trigger] distinct@[j], states),
            forall|j: int| 0 <= j < arms@.len() ==> edge_wf(#[trigger] arms@[j].1, states),
            arms_list(arms@, edges@),
            at.len() == g,
            forall|h: int| 0 <= h < g && h != big ==> 0 <= #[trigger] at[h] < arms@.len() && arms@[at[h]].1 == distinct@[h],
        decreases distinct@.len() - g,
    {
        let ghost before = arms@;
        if g != big {
            let e = distinct[g];
            arms.push((classes_of(edges, e), e));
            proof {
                assert(arms@[before.len() as int].1 == distinct@[g as int]);
            }
        }
        proof {
            let ghost at0 = at;
            at = at.push(before.len() as int);
            assert forall|h: int| 0 <= h < g + 1 && h != big implies 0 <= #[trigger] at[h] < arms@.len() && arms@[at[h]].1 == distinct@[h] by {
                if h < g {
                    assert(at[h] == at0[h]);
                    assert(arms@[at0[h]] == before[at0[h]]);
                }
            }
            assert forall|j: int| #![trigger arms@[j]] 0 <= j < arms@.len() implies forall|x: u8|
                #![trigger arms@[j].0@.contains(x)] arms@[j].0@.contains(x) <==> ((x as int) < edges@.len() && edges@[x as int] == arms@[j].1) by {
                if j < before.len() {
                    assert(arms@[j] == before[j]);
                }
            }
        }
        g += 1;
    }
    let default = distinct[big];
    proof {
        assert(arms_list(arms@, edges@));
        assert(edge_wf(default, states));
        assert forall|c: int| #![trigger edges@[c]] 0 <= c < edges@.len() implies (edges@[c] == default || exists|g: int|
            0 <= g < arms@.len() && arms@[g].1 == edges@[c]) by {
            assert(distinct@.contains(edges@[c]));
            let h = choose|h: int| 0 <= h < distinct@.len() && distinct@[h] == edges@[c];
            if h != big {
                assert(0 <= at[h] < arms@.len() && arms@[at[h]].1 == edges@[c]);
            }
        }
    }
    assert(grouped(arms@, default, edges@, states));
    Some((arms, default))
}

/// `arms` and `default` are a row's grouping ([`group`]): every edge names
/// a block below `states`, an arm lists exactly the classes whose edge is
/// its own, and a class's edge is the default or an arm's.
pub(crate) open spec fn grouped(arms: Seq<(Vec<u8>, Edge)>, default: Edge, edges: Seq<Edge>, states: int) -> bool {
    &&& edge_wf(default, states)
    &&& forall|j: int| 0 <= j < arms.len() ==> edge_wf(#[trigger] arms[j].1, states)
    &&& arms_list(arms, edges)
    &&& forall|c: int|
        #![trigger edges[c]]
        0 <= c < edges.len() ==> (edges[c] == default || exists|g: int| 0 <= g < arms.len() && arms[g].1 == edges[c])
}

/// Every arm of `arms` lists exactly the classes whose edge in `edges` is
/// its own.
pub(crate) open spec fn arms_list(arms: Seq<(Vec<u8>, Edge)>, edges: Seq<Edge>) -> bool {
    forall|j: int|
        #![trigger arms[j]]
        0 <= j < arms.len() ==> forall|x: u8|
            #![trigger arms[j].0@.contains(x)]
            arms[j].0@.contains(x) <==> ((x as int) < edges.len() && edges[x as int] == arms[j].1)
}

/// State `s`'s run classes: the classes of the units that do not leave
/// its run, each of which must loop back to `s` with no effect; `None` when
/// a class's units disagree or a run class has an effect.
fn run_classes(op: &OnePass, run: &onepass::Run, edges: &Vec<Edge>, s: usize) -> (r: Option<Vec<u8>>)
    requires
        edges@.len() == op.stride,
        op.stride <= 256,
        s <= u32::MAX,
    ensures
        r matches Some(cs) ==> forall|j: int|
            0 <= j < cs@.len() ==> (#[trigger] cs@[j] as int) < edges@.len() && edges@[cs@[j] as int] == (Edge::Go {
                looks: 0,
                saves: 0,
                wins: false,
                to: s as u32,
            }),
{
    // Each class's units, and how many of them stay in the run, in one
    // pass over the units.
    let mut units = [0usize; 256];
    let mut stay = [0usize; 256];
    let mut b: usize = 0;
    while b < 256
        invariant
            b <= 256,
            forall|k: int| 0 <= k < 256 ==> stay@[k] <= #[trigger] units@[k] <= b,
        decreases 256 - b,
    {
        let k = op.classes[b] as usize;
        units[k] += 1;
        if run.exit[b / 8] & (1u8 << ((b % 8) as u8)) == 0 {
            stay[k] += 1;
        }
        b += 1;
    }
    let mut classes: Vec<u8> = Vec::new();
    let mut c: usize = 0;
    while c < op.stride
        invariant
            c <= op.stride <= 256,
            edges@.len() == op.stride,
            s <= u32::MAX,
            forall|j: int|
                0 <= j < classes@.len() ==> (#[trigger] classes@[j] as int) < edges@.len() && edges@[classes@[j] as int] == (
                Edge::Go { looks: 0, saves: 0, wins: false, to: s as u32 }),
        decreases op.stride - c,
    {
        let units = units[c];
        let looping = stay[c];
        if looping != 0 {
            let back = match edges[c] {
                Edge::Go { looks, saves, wins, to } => looks == 0 && saves == 0 && !wins && to as usize == s,
                Edge::Stop => false,
            };
            if looping != units || !back {
                return None;
            }
            let ghost before = classes@;
            classes.push(c as u8);
            proof {
                assert(classes@[before.len() as int] == c as u8);
                assert(forall|j: int| 0 <= j < before.len() ==> classes@[j] == before[j]);
            }
        }
        c += 1;
    }
    Some(classes)
}

/// The record a state's match makes.
pub(crate) open spec fn rec_of(a: Option<onepass::Accept>) -> Option<Record> {
    match a {
        Some(a) => Some(Record { looks: a.looks, saves: a.slots }),
        None => None,
    }
}

/// The edge transition `t` lowers to.
pub(crate) open spec fn trans_edge(t: onepass::Trans) -> Edge {
    if t.state == DEAD {
        Edge::Stop
    } else {
        Edge::Go { looks: t.looks, saves: t.slots, wins: t.match_wins, to: t.state }
    }
}

/// Block `blk` is table state `s`'s: the dead state's stops; any other's
/// records as the state does ([`OnePass::records`]), ends with its match,
/// takes each class's transition, and runs only over classes that come
/// back to it with no effect, when it has a run.
pub(crate) open spec fn block_ok(op: OnePass, blk: Block, s: int) -> bool {
    if s == DEAD as int {
        &&& blk.run@.len() == 0
        &&& blk.record is None
        &&& blk.arms@.len() == 0
        &&& blk.default == Edge::Stop
        &&& blk.end is None
    } else {
        &&& blk.end == rec_of(op.accept@[s])
        &&& blk.record == (if op.records(s) {
            rec_of(op.accept@[s])
        } else {
            None
        })
        &&& forall|c: u8| (c as int) < op.stride ==> #[trigger] spec::edge_spec(blk, c) == trans_edge(op.trans@[s * op.stride + c])
        &&& forall|c: u8|
            #[trigger] blk.run@.contains(c) ==> (c as int) < op.stride && trans_edge(op.trans@[s * op.stride + c]) == (Edge::Go {
                looks: 0,
                saves: 0,
                wins: false,
                to: s as u32,
            })
        &&& blk.run@.len() > 0 ==> op.runs@[s] is Some
    }
}

/// `p` is `op` lowered: its blocks are the table's states', and it reads
/// the table's classes, start, slots and newline.
pub(crate) open spec fn lowers(op: OnePass, p: Program) -> bool {
    &&& p.blocks@.len() == op.accept@.len()
    &&& op.accept@[DEAD as int] is None
    &&& p.blocks@.len() <= MAX_STATES
    &&& forall|s: int| 0 <= s < p.blocks@.len() ==> #[trigger] block_ok(op, p.blocks@[s], s)
    &&& p.classes == op.classes
    &&& p.start == op.start.state
    &&& p.slots as int == op.slots
    &&& p.newline == op.newline
}

/// The arms and default of a block built by [`group`] from `edges` pick,
/// for each class, its edge.
proof fn lemma_arms_pick(blk: Block, edges: Seq<Edge>, c: u8, i: int)
    requires
        0 <= i,
        (c as int) < edges.len(),
        arms_list(blk.arms@, edges),
        edges[c as int] == blk.default || exists|g: int| i <= g < blk.arms@.len() && blk.arms@[g].1 == edges[c as int],
    ensures
        spec::edge_from(blk, c, i) == edges[c as int],
    decreases blk.arms@.len() - i,
{
    if i < blk.arms@.len() {
        if blk.arms@[i].0@.contains(c) {
        } else {
            if edges[c as int] != blk.default {
                let g = choose|g: int| i <= g < blk.arms@.len() && blk.arms@[g].1 == edges[c as int];
                if g == i {
                    assert(blk.arms@[i].0@.contains(c));
                }
                assert(i + 1 <= g);
            }
            lemma_arms_pick(blk, edges, c, i + 1);
        }
    }
}

/// `op` as a program, or `None` when it is not one this lowering takes: the
/// table's sizes disagree or are past OP1's limits, the dead state has a
/// match or a run, a transition leaves the table, a class is outside the
/// table, or a run's units are not whole classes. Its search answers as
/// the table's ([`OnePass::steps`], `OnePass::search`'s; JS4): the
/// program's meaning ([`spec::ir_search`]) is the table's answer, for every
/// subject and start, when the table is well formed.
pub(crate) fn lower(op: &OnePass) -> (r: Option<Program>)
    ensures
        r matches Some(p) ==> p.wf() && lowers(*op, p),
        r matches Some(p) ==> op.wf() ==> forall|s: Seq<u8>, at: int, out: Seq<usize>|
            0 <= at <= s.len() && out.len() == p.width_spec() ==> #[trigger] spec::ir_search(p, s, at, out) == Some(
                op.steps(s, op.start.state as int, at, onepass::unset_slots(p.width_spec() as nat), None, out),
            ),
{
    let states = op.accept.len();
    let stride = op.stride;
    if states == 0 || states > MAX_STATES || stride == 0 || stride > 256 || op.runs.len() != states || op.slots
        > WIDE || (op.start.state as usize) >= states {
        return None;
    }
    proof {
        assert(states * stride <= MAX_STATES * 256) by (nonlinear_arith)
            requires
                states <= MAX_STATES,
                stride <= 256,
        ;
    }
    if op.trans.len() != states * stride {
        return None;
    }
    match op.accept[DEAD as usize] {
        Some(_) => return None,
        None => {},
    }
    match op.runs[DEAD as usize] {
        Some(_) => return None,
        None => {},
    }
    let mut b: usize = 0;
    while b < 256
        invariant
            b <= 256,
        decreases 256 - b,
    {
        if op.classes[b] as usize >= stride {
            return None;
        }
        b += 1;
    }
    let mut i: usize = 0;
    while i < op.trans.len()
        invariant
            i <= op.trans@.len(),
            forall|j: int| 0 <= j < i ==> (#[trigger] op.trans@[j].state as int) < states,
        decreases op.trans@.len() - i,
    {
        if !into_table(op.trans[i], states) {
            return None;
        }
        i += 1;
    }
    let mut blocks: Vec<Block> = Vec::with_capacity(states);
    blocks.push(Block { run: Vec::new(), record: None, arms: Vec::new(), default: Edge::Stop, end: None });
    let mut s: usize = 1;
    while s < states
        invariant
            1 <= s <= states <= MAX_STATES,
            0 < stride <= 256,
            states * stride <= MAX_STATES * 256,
            op.trans@.len() == states * stride,
            op.accept@.len() == states,
            op.runs@.len() == states,
            op.stride == stride,
            blocks@.len() == s,
            forall|j: int| 0 <= j < op.trans@.len() ==> (#[trigger] op.trans@[j].state as int) < states,
            forall|j: int| 0 <= j < blocks@.len() ==> block_wf(#[trigger] blocks@[j], states as int),
            forall|j: int| 0 <= j < blocks@.len() ==> block_ok(*op, #[trigger] blocks@[j], j),
        decreases states - s,
    {
        let mut edges: Vec<Edge> = Vec::with_capacity(stride);
        let mut c: usize = 0;
        while c < stride
            invariant
                c <= stride <= 256,
                s < states,
                op.stride == stride,
                states * stride <= MAX_STATES * 256,
                op.trans@.len() == states * stride,
                edges@.len() == c,
                forall|j: int| 0 <= j < op.trans@.len() ==> (#[trigger] op.trans@[j].state as int) < states,
                forall|j: int| 0 <= j < edges@.len() ==> edge_wf(#[trigger] edges@[j], states as int),
                forall|j: int| 0 <= j < edges@.len() ==> #[trigger] edges@[j] == trans_edge(op.trans@[s * stride + j]),
            decreases stride - c,
        {
            proof {
                lemma_cell(s as int, c as int, stride as int, states as int);
            }
            let t = op.trans[s * stride + c];
            assert(op.trans@[s * stride + c].state as int == t.state as int);
            edges.push(edge_of(t));
            c += 1;
        }
        let accept = match op.accept[s] {
            Some(a) => Some(Record { looks: a.looks, saves: a.slots }),
            None => None,
        };
        // The state records before the end when its match does not need `\z`
        // (`OnePass::records`).
        let rec = match op.accept[s] {
            Some(a) => if a.looks & onepass::LOOK_END == 0 {
                accept
            } else {
                None
            },
            None => None,
        };
        let mut run: Vec<u8> = Vec::new();
        match &op.runs[s] {
            Some(r) => {
                match run_classes(op, r, &edges, s) {
                    Some(cs) => run = cs,
                    None => return None,
                }
            },
            None => {},
        }
        let (arms, default) = match group(&edges, Ghost(states as int)) {
            Some(g) => g,
            None => return None,
        };
        let blk = Block { run, record: rec, arms, default, end: accept };
        assert(block_wf(blk, states as int));
        proof {
            assert forall|c: u8| (c as int) < op.stride implies #[trigger] spec::edge_spec(blk, c) == trans_edge(
                op.trans@[s * op.stride + c],
            ) by {
                assert(edges@[c as int] == blk.default || exists|g: int|
                    0 <= g < blk.arms@.len() && blk.arms@[g].1 == edges@[c as int]);
                lemma_arms_pick(blk, edges@, c, 0);
            }
            assert forall|c: u8| #[trigger] blk.run@.contains(c) implies (c as int) < op.stride && trans_edge(
                op.trans@[s * op.stride + c],
            ) == (Edge::Go { looks: 0, saves: 0, wins: false, to: s as u32 }) by {
                let k = choose|k: int| 0 <= k < blk.run@.len() && blk.run@[k] == c;
                assert(edges@[blk.run@[k] as int] == (Edge::Go { looks: 0, saves: 0, wins: false, to: s as u32 }));
            }
            assert(block_ok(*op, blk, s as int));
        }
        let ghost before = blocks@;
        blocks.push(blk);
        proof {
            assert forall|j: int| 0 <= j < blocks@.len() implies block_ok(*op, #[trigger] blocks@[j], j) by {
                if j < before.len() {
                    assert(blocks@[j] == before[j]);
                }
            }
        }
        s += 1;
    }
    let p = Program {
        classes: op.classes,
        blocks,
        start: op.start.state,
        slots: op.slots as u8,
        newline: op.newline,
    };
    proof {
        assert(lowers(*op, p));
        assert forall|s: Seq<u8>, at: int, out: Seq<usize>|
            op.wf() && 0 <= at <= s.len() && out.len() == p.width_spec() implies #[trigger] spec::ir_search(p, s, at, out) == Some(
                op.steps(s, op.start.state as int, at, onepass::unset_slots(p.width_spec() as nat), None, out),
            ) by {
            refine::lemma_lowered_search(*op, p, s, at, out);
        }
    }
    Some(p)
}


/// The edge a dense DFA entry `n` lowers to, in a table of rows of
/// `stride`: the dead state stops, any other goes to its row's block.
pub(crate) open spec fn dense_edge_spec(n: u32, stride: int) -> Edge {
    if n & dense::F_DEAD != 0 {
        Edge::Stop
    } else {
        Edge::Go { looks: 0, saves: 0, wins: false, to: (dense::row_of(n) / stride) as u32 }
    }
}

/// The edge of a dense DFA entry `n` into a table of `states` rows of
/// `stride` ([`dense_edge_spec`]), or `None` when the row is not one of the
/// table's.
fn dense_edge(n: u32, stride: usize, states: usize) -> (r: Option<Edge>)
    requires
        stride > 0,
    ensures
        r matches Some(e) ==> edge_wf(e, states as int) && e == dense_edge_spec(n, stride as int),
        r is Some && n & dense::F_DEAD == 0 ==> dense::row_of(n) % (stride as int) == 0 && dense::row_of(n) / (stride as int)
            < states,
{
    if n & dense::F_DEAD != 0 {
        return Some(Edge::Stop);
    }
    let row = (n & dense::ROW_MASK) as usize;
    if !row.is_multiple_of(stride) {
        return None;
    }
    let to = row / stride;
    if to >= states || to > u32::MAX as usize {
        return None;
    }
    Some(Edge::Go { looks: 0, saves: 0, wins: false, to: to as u32 })
}

/// A unit column's entry as the lowering takes it: a dead entry is the
/// dead state's (row 0) and no match, and no entry takes the final
/// newline for a tail `$` (that only the end column does).
pub(crate) open spec fn unit_entry_ok(n: u32, stride: int, states: int) -> bool {
    &&& n & dense::F_DEAD != 0 ==> n & dense::F_MATCH == 0 && dense::row_of(n) == 0
    &&& n & dense::F_DEAD == 0 ==> dense::row_of(n) % stride == 0 && dense::row_of(n) / stride < states
    &&& n & dense::F_TAIL == 0
}

/// The record a dense end column's entry `n` lowers to.
pub(crate) open spec fn dense_end(n: u32) -> Option<Record> {
    if n & dense::F_MATCH != 0 {
        Some(Record {
            looks: 0,
            saves: if n & dense::F_TAIL != 0 {
                1
            } else {
                0
            },
        })
    } else {
        None
    }
}

/// Block `blk` is state `s`'s of the dense table `t`: row 0's (all dead)
/// stops; any other takes each class's entry, records at each step
/// exactly when every class enters a match, ends with its end column's
/// match, and runs only over classes that come back to it.
pub(crate) open spec fn dense_block_ok(t: dense::Table, blk: Block, s: int, states: int) -> bool {
    let stride = t.stride as int;
    let ncl = stride - 2;
    let base = s * stride;
    if s == 0 {
        &&& blk.run@.len() == 0
        &&& blk.record is None
        &&& blk.arms@.len() == 0
        &&& blk.default == Edge::Stop
        &&& blk.end is None
        &&& forall|c: int| 0 <= c < ncl ==> #[trigger] t.trans@[c] & dense::F_DEAD != 0
        &&& t.trans@[ncl] & dense::F_MATCH == 0
    } else {
        &&& forall|c: u8|
            (c as int) < ncl ==> #[trigger] spec::edge_spec(blk, c) == dense_edge_spec(t.trans@[base + c], stride)
                && unit_entry_ok(t.trans@[base + c], stride, states)
        &&& blk.record is Some ==> blk.record == Some(Record { looks: 0, saves: 0 }) && forall|c: int|
            0 <= c < ncl ==> #[trigger] t.trans@[base + c] & dense::F_MATCH != 0
        &&& blk.record is None ==> forall|c: int| 0 <= c < ncl ==> #[trigger] t.trans@[base + c] & dense::F_MATCH == 0
        &&& blk.end == dense_end(t.trans@[base + ncl])
        &&& forall|c: u8|
            #[trigger] blk.run@.contains(c) ==> (c as int) < ncl && dense_edge_spec(t.trans@[base + c], stride) == (Edge::Go {
                looks: 0,
                saves: 0,
                wins: false,
                to: s as u32,
            })
        &&& blk.run@.len() > 0 ==> blk.record is None
    }
}

/// `p` is the dense table `t`'s start `k` lowered.
pub(crate) open spec fn lowers_dense(t: dense::Table, k: int, p: Program) -> bool {
    let stride = t.stride as int;
    let e = t.starts[k];
    &&& 2 <= stride
    &&& p.blocks@.len() * stride == t.trans@.len()
    &&& p.blocks@.len() <= MAX_STATES
    &&& forall|s: int| 0 <= s < p.blocks@.len() ==> #[trigger] dense_block_ok(t, p.blocks@[s], s, p.blocks@.len() as int)
    &&& p.classes == t.classes
    &&& p.slots <= 1
    &&& forall|s: int|
        0 <= s < p.blocks@.len() ==> ((#[trigger] p.blocks@[s]).end is Some && p.blocks@[s].end->Some_0.saves != 0 ==> p.slots == 1)
    &&& dense::row_of(e) == p.start as int * stride
}

/// The rows the lowering reads: `s * stride + c` for a column `c` of a row
/// `s` below `states`.
proof fn lemma_dense_cell(s: int, c: int, stride: int, states: int)
    requires
        0 <= s < states,
        0 <= c < stride,
    ensures
        0 <= s * stride + c < states * stride,
        (s + 1) * stride == s * stride + stride,
{
    assert(s * stride + c < states * stride) by (nonlinear_arith)
        requires
            0 <= s < states,
            0 <= c < stride,
    ;
    assert((s + 1) * stride == s * stride + stride) by (nonlinear_arith);
}

/// A dense DFA's forward table (DN1) as a program, for its search from
/// start entry `k`, or `None` when it does not lower: a state's match
/// depends on the unit it steps on, or the table is not one this lowering
/// takes (a dead entry that is not the dead state's or that matches, a
/// tail `$`'s match off the end column, a dead state that does not stop).
/// Its search answers as the table's walk ([`dense::Table::fwd`]; JS4).
///
/// - One block per state, in row order; the dead state's block stops.
/// - The table reports a match one unit late: entering a match state on
///   the unit at `at` means a match ends at `at`. A state whose every
///   class enters a match state records a match at each step instead, and
///   one whose end column does at the end; a state where only some classes
///   do does not lower.
/// - A match that took the final newline for a tail `$` ([`dense::F_TAIL`],
///   at the end only) saves slot 0, so the program's slot 0 is set exactly
///   when its match is one, and the VM's end is one before the match's.
/// - A state that records nothing runs over the classes that come back to
///   it.
// Comparisons, not `RangeInclusive::contains`: vstd states it only through `contains_spec`.
#[allow(clippy::manual_range_contains)]
pub(crate) fn lower_dense(t: &dense::Table, k: usize, newline: u8) -> (r: Option<Program>)
    requires
        k < 12,
    ensures
        r matches Some(p) ==> p.wf() && lowers_dense(*t, k as int, p),
        r matches Some(p) ==> t.wf() ==> forall|s: Seq<u8>, at: int, out: Seq<usize>|
            0 <= at <= s.len() && out.len() == p.width_spec() ==> #[trigger] spec::ir_search(p, s, at, out) == Some(
                refine::dense_answer(p, t.fwd(s, at, t.starts[k as int], None), out),
            ),
{
    let stride = t.stride;
    let len = t.trans.len();
    if stride < 2 || stride > 258 || len == 0 || !len.is_multiple_of(stride) {
        return None;
    }
    let states = len / stride;
    if states > MAX_STATES {
        return None;
    }
    proof {
        assert(states * stride == len) by (nonlinear_arith)
            requires
                states == len / stride,
                len % stride == 0,
                stride > 0,
        ;
    }
    let ncl = stride - 2;
    let e0 = t.starts[k];
    // A dead start is the dead state's.
    if e0 & dense::F_DEAD != 0 && e0 & dense::ROW_MASK != 0 {
        return None;
    }
    let start = match dense_edge(e0, stride, states) {
        Some(Edge::Go { to, .. }) => to,
        // A dead start state is block 0's.
        Some(Edge::Stop) => 0,
        None => return None,
    };
    proof {
        if e0 & dense::F_DEAD == 0 {
            assert(dense::row_of(e0) == start as int * stride) by (nonlinear_arith)
                requires
                    dense::row_of(e0) % (stride as int) == 0,
                    start as int == dense::row_of(e0) / (stride as int),
                    stride > 0,
            ;
        }
    }
    let mut tail = false;
    let mut blocks: Vec<Block> = Vec::new();
    let mut base: usize = 0;
    let mut s: usize = 0;
    while s < states
        invariant
            s <= states <= MAX_STATES,
            2 <= stride <= 258,
            stride == t.stride,
            ncl == stride - 2,
            len == t.trans@.len(),
            states * stride == len,
            base == s * stride,
            blocks@.len() == s,
            forall|j: int| 0 <= j < blocks@.len() ==> block_wf(#[trigger] blocks@[j], states as int),
            forall|j: int| 0 <= j < blocks@.len() ==> dense_block_ok(*t, #[trigger] blocks@[j], j, states as int),
            forall|j: int|
                0 <= j < blocks@.len() ==> ((#[trigger] blocks@[j]).end is Some && blocks@[j].end->Some_0.saves != 0 ==> tail),
        decreases states - s,
    {
        proof {
            lemma_dense_cell(s as int, 0, stride as int, states as int);
            lemma_dense_cell(s as int, stride as int - 1, stride as int, states as int);
        }
        let mut edges: Vec<Edge> = Vec::new();
        let mut matches: usize = 0;
        let mut c: usize = 0;
        while c < ncl
            invariant
                c <= ncl,
                ncl == stride - 2,
                2 <= stride <= 258,
                stride == t.stride,
                base + stride <= len == t.trans@.len(),
                edges@.len() == c,
                matches <= c,
                forall|j: int| 0 <= j < edges@.len() ==> edge_wf(#[trigger] edges@[j], states as int),
                forall|j: int|
                    0 <= j < edges@.len() ==> #[trigger] edges@[j] == dense_edge_spec(t.trans@[base + j], stride as int)
                        && unit_entry_ok(t.trans@[base + j], stride as int, states as int),
                matches == 0 ==> forall|j: int| 0 <= j < c ==> #[trigger] t.trans@[base + j] & dense::F_MATCH == 0,
                matches == c ==> forall|j: int| 0 <= j < c ==> #[trigger] t.trans@[base + j] & dense::F_MATCH != 0,
            decreases ncl - c,
        {
            let n = t.trans[base + c];
            // A dead entry is the dead state's, which does not match; a
            // tail `$`'s match ends only at the end.
            if n & dense::F_DEAD != 0 && (n & dense::F_MATCH != 0 || n & dense::ROW_MASK != 0) {
                return None;
            }
            if n & dense::F_TAIL != 0 {
                return None;
            }
            if n & dense::F_MATCH != 0 {
                matches += 1;
            }
            match dense_edge(n, stride, states) {
                Some(e) => edges.push(e),
                None => return None,
            }
            c += 1;
        }
        // A match on some classes and not on others has no record.
        if matches != 0 && matches != ncl {
            return None;
        }
        let record = if matches != 0 {
            Some(Record { looks: 0, saves: 0 })
        } else {
            None
        };
        let eoi = t.trans[base + ncl];
        let end = if eoi & dense::F_MATCH != 0 {
            if eoi & dense::F_TAIL != 0 {
                tail = true;
                Some(Record { looks: 0, saves: 1 })
            } else {
                Some(Record { looks: 0, saves: 0 })
            }
        } else {
            None
        };
        // The dead state stops: every unit column is dead, and the end column
        // has no match.
        if s == 0 {
            if record.is_some() || end.is_some() {
                return None;
            }
            let mut c: usize = 0;
            while c < ncl
                invariant
                    c <= ncl,
                    ncl == stride - 2,
                    s == 0,
                    base == 0,
                    base + stride <= len == t.trans@.len(),
                    forall|j: int| 0 <= j < c ==> #[trigger] t.trans@[j] & dense::F_DEAD != 0,
                decreases ncl - c,
            {
                if t.trans[c] & dense::F_DEAD == 0 {
                    return None;
                }
                c += 1;
            }
        }
        // The classes that come back to this state, in a state that records
        // nothing (a recording one records at each of them).
        let mut run: Vec<u8> = Vec::new();
        if s != 0 && record.is_none() {
            let mut c: usize = 0;
            while c < ncl
                invariant
                    c <= ncl <= 256,
                    edges@.len() == ncl,
                    s <= u32::MAX,
                    forall|j: int|
                        0 <= j < run@.len() ==> (#[trigger] run@[j] as int) < ncl && edges@[run@[j] as int] == (Edge::Go {
                            looks: 0,
                            saves: 0,
                            wins: false,
                            to: s as u32,
                        }),
                decreases ncl - c,
            {
                match edges[c] {
                    Edge::Go { looks, saves, wins, to } => {
                        if to as usize == s && looks == 0 && saves == 0 && !wins {
                            let ghost before = run@;
                            run.push(c as u8);
                            proof {
                                assert(run@[before.len() as int] == c as u8);
                                assert(forall|j: int| 0 <= j < before.len() ==> run@[j] == before[j]);
                            }
                        }
                    },
                    Edge::Stop => {},
                }
                c += 1;
            }
        }
        let (arms, default) = if s == 0 {
            (Vec::new(), Edge::Stop)
        } else {
            match group(&edges, Ghost(states as int)) {
                Some(g) => g,
                None => return None,
            }
        };
        let blk = Block { run, record, arms, default, end };
        assert(block_wf(blk, states as int));
        proof {
            assert(blk.end == dense_end(t.trans@[base + ncl]));
            if s != 0 {
                assert forall|c: u8| (c as int) < ncl implies #[trigger] spec::edge_spec(blk, c) == dense_edge_spec(
                    t.trans@[base + c],
                    stride as int,
                ) && unit_entry_ok(t.trans@[base + c], stride as int, states as int) by {
                    assert(edges@[c as int] == blk.default || exists|g: int|
                        0 <= g < blk.arms@.len() && blk.arms@[g].1 == edges@[c as int]);
                    lemma_arms_pick(blk, edges@, c, 0);
                }
                assert forall|c: u8| #[trigger] blk.run@.contains(c) implies (c as int) < ncl && dense_edge_spec(
                    t.trans@[base + c],
                    stride as int,
                ) == (Edge::Go { looks: 0, saves: 0, wins: false, to: s as u32 }) by {
                    let j = choose|j: int| 0 <= j < blk.run@.len() && blk.run@[j] == c;
                    assert(edges@[blk.run@[j] as int] == (Edge::Go { looks: 0, saves: 0, wins: false, to: s as u32 }));
                }
            }
            if s == 0 {
                assert(blk.end is None);
                assert(t.trans@[ncl as int] & dense::F_MATCH == 0);
                assert(forall|c: int| 0 <= c < ncl ==> #[trigger] t.trans@[c] & dense::F_DEAD != 0);
            } else {
                assert(blk.record is Some ==> forall|c: int| 0 <= c < ncl ==> #[trigger] t.trans@[base + c] & dense::F_MATCH != 0);
                assert(blk.record is None ==> forall|c: int| 0 <= c < ncl ==> #[trigger] t.trans@[base + c] & dense::F_MATCH == 0);
            }
            assert(dense_block_ok(*t, blk, s as int, states as int));
        }
        let ghost before = blocks@;
        blocks.push(blk);
        proof {
            assert forall|j: int| 0 <= j < blocks@.len() implies dense_block_ok(*t, #[trigger] blocks@[j], j, states as int) by {
                if j < before.len() {
                    assert(blocks@[j] == before[j]);
                }
            }
            assert forall|j: int|
                0 <= j < blocks@.len() implies ((#[trigger] blocks@[j]).end is Some && blocks@[j].end->Some_0.saves != 0 ==> tail) by {
                if j < before.len() {
                    assert(blocks@[j] == before[j]);
                }
            }
        }
        base += stride;
        s += 1;
    }
    if (start as usize) >= blocks.len() {
        return None;
    }
    let p = Program {
        classes: t.classes,
        blocks,
        start,
        slots: if tail {
            1
        } else {
            0
        },
        newline,
    };
    proof {
        assert(lowers_dense(*t, k as int, p));
        assert forall|s: Seq<u8>, at: int, out: Seq<usize>|
            t.wf() && 0 <= at <= s.len() && out.len() == p.width_spec() implies #[trigger] spec::ir_search(p, s, at, out) == Some(
                refine::dense_answer(p, t.fwd(s, at, t.starts[k as int], None), out),
            ) by {
            refine::lemma_dense_search(*t, k as int, p, s, at, out);
        }
    }
    Some(p)
}


/// The tries a find program makes before it hands the search back
/// (`Found::Resume`): the most the checker's `movz w13` form takes
/// ([`check::KMAX`], a 4-bit immediate).
pub const FIND_TRIES: u32 = 15;

/// What an unanchored search of a program skips without a try (JF1): the
/// start positions none of whose searches can match, read off the start
/// block.
#[derive(Clone, Debug, PartialEq, Eq)]
#[verifier::allow(autoderive_clone_without_spec)]
pub struct Find {
    /// A block whose run is the classes a search from a position stops at
    /// with no match: not in the start block's run, its edge `Stop`, and
    /// no record (none when the start block records). It has no record,
    /// arms or end, so its code is a run alone.
    pub scan: Block,
    /// Every edge of the start block that goes on needs a start of line
    /// (`LOOK_START_LINE`), and the block has no run or record: a position
    /// after a unit that is not the newline cannot start a match.
    pub line: bool,
    /// The start block has an end record: a search at the end can match.
    pub at_end: bool,
    /// The path slots some edge saves (bits below [`Program::width`]) and slot 0,
    /// which the returns write: what a failed try sets back.
    pub resets: u32,
}

/// `e` does not go on, or needs a start of line.
pub open spec fn line_edge(e: Edge) -> bool {
    match e {
        Edge::Stop => true,
        Edge::Go { looks, .. } => looks & LOOK_START_LINE != 0,
    }
}

/// `f` is what [`find_of`] reads off `p`.
pub(crate) open spec fn find_ok(p: Program, f: Find) -> bool {
    let b0 = p.blocks@[p.start as int];
    &&& f.scan.record is None
    &&& f.scan.arms@.len() == 0
    &&& f.scan.default is Stop
    &&& f.scan.end is None
    &&& forall|c: u8| #[trigger] f.scan.run@.contains(c) ==> b0.record is None && !b0.run@.contains(c) && spec::edge_spec(b0, c)
        is Stop
    &&& f.line ==> b0.run@.len() == 0 && b0.record is None && line_edge(b0.default) && forall|j: int|
        0 <= j < b0.arms@.len() ==> line_edge(#[trigger] b0.arms@[j].1)
    &&& f.at_end == b0.end is Some
}

/// [`line_edge`], computed.
fn line_edge_exec(e: Edge) -> (r: bool)
    ensures
        r == line_edge(e),
{
    match e {
        Edge::Stop => true,
        Edge::Go { looks, .. } => looks & LOOK_START_LINE != 0,
    }
}

/// `r` with the slots edge `e` saves.
pub(crate) open spec fn with_saves(r: u32, e: Edge) -> u32 {
    match e {
        Edge::Go { saves, .. } => r | saves,
        Edge::Stop => r,
    }
}

/// `r` with the slots block `blk`'s default and first `j` arms save.
pub(crate) open spec fn arms_acc(r: u32, blk: Block, j: int) -> u32
    decreases j,
{
    if j <= 0 {
        with_saves(r, blk.default)
    } else {
        with_saves(arms_acc(r, blk, j - 1), blk.arms@[j - 1].1)
    }
}

/// The slots the edges of `p`'s first `i` blocks save.
pub(crate) open spec fn saves_upto(p: Program, i: int) -> u32
    decreases i,
{
    if i <= 0 {
        0
    } else {
        arms_acc(saves_upto(p, i - 1), p.blocks@[i - 1], p.blocks@[i - 1].arms@.len() as int)
    }
}

/// The slots some edge of `p` saves.
pub(crate) open spec fn saves_all(p: Program) -> u32 {
    saves_upto(p, p.blocks@.len() as int)
}

/// Every slot that `saves` names, some edge of `p` saves.
pub(crate) open spec fn saves_in(saves: u32, p: Program) -> bool {
    forall|k: int| 0 <= k < 32 && #[trigger] sim::bit(saves, k) ==> sim::bit(saves_all(p), k)
}

/// A slot of either operand is a slot of their union.
proof fn lemma_bit_or(x: u32, y: u32, k: int)
    requires
        0 <= k < 32,
    ensures
        sim::bit(x | y, k) == (sim::bit(x, k) || sim::bit(y, k)),
{
    let s = k as u32;
    assert(((x | y) & (1u32 << s) != 0) == ((x & (1u32 << s) != 0) || (y & (1u32 << s) != 0))) by (bit_vector)
        requires
            s < 32,
    ;
}

/// [`with_saves`] keeps `r`'s slots and adds `e`'s.
proof fn lemma_with_saves(r: u32, e: Edge, k: int)
    requires
        0 <= k < 32,
    ensures
        sim::bit(r, k) ==> sim::bit(with_saves(r, e), k),
        e matches Edge::Go { saves, .. } ==> (sim::bit(saves, k) ==> sim::bit(with_saves(r, e), k)),
{
    if let Edge::Go { saves, .. } = e {
        lemma_bit_or(r, saves, k);
    }
}

/// [`arms_acc`] keeps `r`'s slots and adds its edges'.
proof fn lemma_arms_acc(r: u32, blk: Block, j: int, k: int)
    requires
        0 <= k < 32,
        0 <= j <= blk.arms@.len(),
    ensures
        sim::bit(r, k) ==> sim::bit(arms_acc(r, blk, j), k),
        blk.default matches Edge::Go { saves, .. } ==> (sim::bit(saves, k) ==> sim::bit(arms_acc(r, blk, j), k)),
        forall|i: int|
            0 <= i < j ==> (#[trigger] blk.arms@[i].1 matches Edge::Go { saves, .. } ==> (sim::bit(saves, k) ==> sim::bit(arms_acc(r, blk, j), k))),
    decreases j,
{
    lemma_with_saves(r, blk.default, k);
    if j > 0 {
        lemma_arms_acc(r, blk, j - 1, k);
        lemma_with_saves(arms_acc(r, blk, j - 1), blk.arms@[j - 1].1, k);
    }
}

/// [`saves_upto`] keeps the slots it has as more blocks join.
proof fn lemma_saves_upto_mono(p: Program, i: int, m: int, k: int)
    requires
        0 <= k < 32,
        0 <= i <= m <= p.blocks@.len(),
    ensures
        sim::bit(saves_upto(p, i), k) ==> sim::bit(saves_upto(p, m), k),
    decreases m - i,
{
    if i < m {
        lemma_saves_upto_mono(p, i, m - 1, k);
        let b = p.blocks@[m - 1];
        lemma_arms_acc(saves_upto(p, m - 1), b, b.arms@.len() as int, k);
    }
}

/// Every edge of block `b` of `p` saves only slots [`saves_all`] names.
pub(crate) proof fn lemma_block_saves(p: Program, b: int)
    requires
        0 <= b < p.blocks@.len(),
    ensures
        p.blocks@[b].default matches Edge::Go { saves, .. } ==> saves_in(saves, p),
        forall|j: int| 0 <= j < p.blocks@[b].arms@.len() ==> (#[trigger] p.blocks@[b].arms@[j].1 matches Edge::Go { saves, .. } ==> saves_in(saves, p)),
{
    let blk = p.blocks@[b];
    let nb = p.blocks@.len() as int;
    let na = blk.arms@.len() as int;
    if let Edge::Go { saves, .. } = blk.default {
        assert forall|k: int| 0 <= k < 32 && #[trigger] sim::bit(saves, k) implies sim::bit(saves_all(p), k) by {
            lemma_arms_acc(saves_upto(p, b), blk, na, k);
            lemma_saves_upto_mono(p, b + 1, nb, k);
        }
    }
    assert forall|j: int| 0 <= j < na implies (#[trigger] blk.arms@[j].1 matches Edge::Go { saves, .. } ==> saves_in(saves, p)) by {
        if let Edge::Go { saves, .. } = blk.arms@[j].1 {
            assert forall|k: int| 0 <= k < 32 && #[trigger] sim::bit(saves, k) implies sim::bit(saves_all(p), k) by {
                lemma_arms_acc(saves_upto(p, b), blk, na, k);
                lemma_saves_upto_mono(p, b + 1, nb, k);
            }
        }
    }
}

/// The resets [`find_of`] computes: the slots below the program's width
/// some edge saves, and slot 0; none at or past the width.
pub(crate) proof fn lemma_resets(p: Program, k: int)
    requires
        0 <= k < 32,
    ensures
        k < p.width_spec() ==> sim::bit((saves_all(p) & p.wmask_spec()) | 1, k) == (k == 0 || sim::bit(saves_all(p), k)),
        k >= p.width_spec() ==> !sim::bit((saves_all(p) & p.wmask_spec()) | 1, k),
{
    let s = k as u32;
    let x = saves_all(p);
    let m = p.wmask_spec();
    if p.slots as int <= SLOTS {
        assert(m == 0xFFFFu32);
        assert(s < 16 ==> (((x & 0xFFFF) | 1) & (1u32 << s) != 0) == (s == 0 || x & (1u32 << s) != 0)) by (bit_vector);
        assert(16 <= s < 32 ==> ((x & 0xFFFF) | 1) & (1u32 << s) == 0) by (bit_vector);
    } else {
        assert(m == 0xFFFF_FFFFu32);
        assert(s < 32 ==> (((x & 0xFFFF_FFFF) | 1) & (1u32 << s) != 0) == (s == 0 || x & (1u32 << s) != 0)) by (bit_vector);
    }
}

/// The resets name no slot at or past the program's width.
pub(crate) proof fn lemma_resets_fit(p: Program)
    ensures
        sim::fits((saves_all(p) & p.wmask_spec()) | 1, p.width_spec() as int),
{
    assert forall|j: int| 0 <= j < 32 && #[trigger] sim::bit((saves_all(p) & p.wmask_spec()) | 1, j) implies j < p.width_spec() by {
        lemma_resets(p, j);
    }
}

/// The skips of an unanchored search of `p` ([`Find`]).
pub(crate) fn find_of(p: &Program) -> (r: Find)
    requires
        p.wf(),
    ensures
        find_ok(*p, r),
        r.resets == (saves_all(*p) & p.wmask_spec()) | 1,
{
    let b0 = &p.blocks[p.start as usize];
    let mut line = b0.run.len() == 0 && b0.record.is_none() && line_edge_exec(b0.default);
    let mut j: usize = 0;
    while j < b0.arms.len()
        invariant
            j <= b0.arms@.len(),
            line ==> b0.run@.len() == 0 && b0.record is None && line_edge(b0.default) && forall|i: int|
                0 <= i < j ==> line_edge(#[trigger] b0.arms@[i].1),
        decreases b0.arms@.len() - j,
    {
        if !line_edge_exec(b0.arms[j].1) {
            line = false;
        }
        j += 1;
    }
    // A line-gated search skips to the next line itself; a class scan
    // there would only hop from unit to unit.
    let mut run: Vec<u8> = Vec::new();
    if b0.record.is_none() && !line {
        let mut c: usize = 0;
        while c < 256
            invariant
                c <= 256,
                b0.record is None,
                line ==> b0.run@.len() == 0 && b0.record is None && line_edge(b0.default) && forall|i: int|
                    0 <= i < b0.arms@.len() ==> line_edge(#[trigger] b0.arms@[i].1),
                forall|d: u8| #[trigger] run@.contains(d) ==> !b0.run@.contains(d) && spec::edge_spec(*b0, d) is Stop,
            decreases 256 - c,
        {
            let u = c as u8;
            if !(has(&b0.run, u)) && matches!(b0.edge(u), Edge::Stop) {
                let ghost old_run = run@;
                run.push(u);
                proof {
                    assert forall|d: u8| #[trigger] run@.contains(d) implies !b0.run@.contains(d) && spec::edge_spec(*b0, d) is Stop by {
                        if d != u {
                            let k = choose|k: int| 0 <= k < run@.len() && run@[k] == d;
                            assert(k < old_run.len());
                            assert(old_run[k] == d);
                            assert(old_run.contains(d));
                        }
                    }
                }
            }
            c += 1;
        }
    }
    let mut resets: u32 = 0;
    let mut b: usize = 0;
    while b < p.blocks.len()
        invariant
            b <= p.blocks@.len(),
            resets == saves_upto(*p, b as int),
        decreases p.blocks@.len() - b,
    {
        let blk = &p.blocks[b];
        let ghost r0 = resets;
        match blk.default {
            Edge::Go { saves, .. } => resets |= saves,
            Edge::Stop => {},
        }
        let mut j: usize = 0;
        while j < blk.arms.len()
            invariant
                j <= blk.arms@.len(),
                b < p.blocks@.len(),
                *blk == p.blocks@[b as int],
                r0 == saves_upto(*p, b as int),
                resets == arms_acc(r0, *blk, j as int),
            decreases blk.arms@.len() - j,
        {
            match blk.arms[j].1 {
                Edge::Go { saves, .. } => resets |= saves,
                Edge::Stop => {},
            }
            j += 1;
        }
        b += 1;
    }
    let scan = Block { run, record: None, arms: Vec::new(), default: Edge::Stop, end: None };
    // Slot 0 too: the returns write it (the match's start).
    Find { scan, line, at_end: b0.end.is_some(), resets: (resets & p.wmask()) | 1 }
}

/// A program's anchored native code (one-pass or dense), as the bytes the
/// C API maps (little-endian words), with the program and each block's
/// first word (`u32::MAX` for a block with no code). Only [`encode`] makes
/// one, so its bytes always carry the checker's certificate (JS1, JS2) and
/// meet [`program_code`] for its program (JS3), proved for every program;
/// the C API maps it with no check at runtime. [`encode_with_x64`] also
/// gives the x86-64 placement of the same operations, which meets
/// [`x64_program_code`] (JS3 on x86-64).
pub struct Encoded {
    bytes: Vec<u8>,
    prog: Program,
    heads: Vec<u32>,
    x64: Option<Vec<u8>>,
}

impl Encoded {
    /// The bytes are certified code that answers as the program, which is
    /// well formed; the x86-64 bytes, when there are any, answer as it too.
    #[verifier::type_invariant]
    spec fn inv(self) -> bool {
        &&& self.bytes@.len() % 4 == 0
        &&& exists|is: Seq<check::Insn>, fs: Seq<check::Facts>| check::cert(check::le_words(self.bytes@), is, fs, self.prog.width_spec())
        &&& validate::program_code(self.bytes@, self.prog, self.heads@)
        &&& self.prog.wf()
        &&& self.x64 matches Some(xb) ==> validate::x64_program_code(xb@, self.prog, self.heads@)
    }

    /// The x86-64 placement of the code's operations (JS3 on x86-64:
    /// [`x64_program_code`]), when [`encode_with_x64`] made it.
    pub fn x64_bytes(&self) -> (r: Option<&[u8]>)
        ensures
            r matches Some(xb) ==> validate::x64_program_code(xb@, self.prog_view(), self.heads_view()),
    {
        proof {
            use_type_invariant(self);
        }
        match &self.x64 {
            Some(xb) => Some(xb.as_slice()),
            None => None,
        }
    }

    /// The program the code is for.
    pub closed spec fn prog_view(self) -> Program {
        self.prog
    }

    /// Each block's first word.
    pub closed spec fn heads_view(self) -> Seq<u32> {
        self.heads@
    }

    /// The code: certified (JS1, JS2) and answering as the program (JS3).
    pub fn bytes(&self) -> (r: &[u8])
        ensures
            r@.len() % 4 == 0,
            exists|is: Seq<check::Insn>, fs: Seq<check::Facts>| check::cert(check::le_words(r@), is, fs, self.prog_view().width_spec()),
            validate::program_code(r@, self.prog_view(), self.heads_view()),
    {
        proof {
            use_type_invariant(self);
            assert(self.prog_view() == self.prog);
        }
        self.bytes.as_slice()
    }

    /// The program the code is for.
    pub fn prog(&self) -> (r: &Program)
        ensures
            *r == self.prog_view(),
    {
        &self.prog
    }

    /// The program the code is for, well formed ([`find_code`] encodes it
    /// again).
    fn into_prog(self) -> (r: Program)
        ensures
            r == self.prog_view(),
            r.wf(),
    {
        proof {
            use_type_invariant(&self);
        }
        self.prog
    }

    /// Each block's first word.
    pub fn heads(&self) -> (r: &[u32])
        ensures
            r@ == self.heads_view(),
    {
        self.heads.as_slice()
    }
}

/// A program's find code (JF1), as the bytes the C API maps (little-endian
/// words), with the program, each block's first word, the try's end and
/// the try. Only [`encode_find`] makes one, so its bytes always carry the
/// checker's certificate (JS1, JS2) and meet [`find_program_code`] for its
/// program (JS3): what `check_find_program` would accept, proved for every
/// program instead of checked. [`encode_find_with_x64`] also gives the
/// x86-64 placement of the same operations, which meets
/// [`x64_find_program_code`] (JF1 on x86-64).
pub struct EncodedFind {
    bytes: Vec<u8>,
    prog: Program,
    heads: Vec<u32>,
    ret: usize,
    tried: usize,
    x64: Option<Vec<u8>>,
}

impl EncodedFind {
    /// The bytes are certified code that answers as the unanchored driver
    /// over the program; the x86-64 bytes, when there are any, answer as
    /// it too.
    #[verifier::type_invariant]
    spec fn inv(self) -> bool {
        &&& self.bytes@.len() % 4 == 0
        &&& exists|is: Seq<check::Insn>, fs: Seq<check::Facts>| check::cert(check::le_words(self.bytes@), is, fs, self.prog.width_spec())
        &&& validate::find_program_code(self.bytes@, self.prog, self.heads@, self.ret, self.tried)
        &&& self.x64 matches Some(xb) ==> validate::x64_find_program_code(xb@, self.prog, self.heads@)
    }

    /// The x86-64 placement of the code's operations (JF1 on x86-64:
    /// [`x64_find_program_code`]), when [`encode_find_with_x64`] made it.
    pub fn x64_bytes(&self) -> (r: Option<&[u8]>)
        ensures
            r matches Some(xb) ==> validate::x64_find_program_code(xb@, self.prog_view(), self.heads_view()),
    {
        proof {
            use_type_invariant(self);
        }
        match &self.x64 {
            Some(xb) => Some(xb.as_slice()),
            None => None,
        }
    }

    /// The program the code is for.
    pub closed spec fn prog_view(self) -> Program {
        self.prog
    }

    /// Each block's first word.
    pub closed spec fn heads_view(self) -> Seq<u32> {
        self.heads@
    }

    /// The try's end.
    pub closed spec fn ret_view(self) -> usize {
        self.ret
    }

    /// The try.
    pub closed spec fn tried_view(self) -> usize {
        self.tried
    }

    /// The code: certified (JS1, JS2) and answering as the unanchored
    /// driver over the program (JS3).
    pub fn bytes(&self) -> (r: &[u8])
        ensures
            r@.len() % 4 == 0,
            exists|is: Seq<check::Insn>, fs: Seq<check::Facts>| check::cert(check::le_words(r@), is, fs, self.prog_view().width_spec()),
            validate::find_program_code(r@, self.prog_view(), self.heads_view(), self.ret_view(), self.tried_view()),
    {
        proof {
            use_type_invariant(self);
            assert(self.prog_view() == self.prog);
        }
        self.bytes.as_slice()
    }

    /// The program the code is for.
    pub fn prog(&self) -> (r: &Program)
        ensures
            *r == self.prog_view(),
    {
        &self.prog
    }

    /// Each block's first word.
    pub fn heads(&self) -> (r: &[u32])
        ensures
            r@ == self.heads_view(),
    {
        self.heads.as_slice()
    }

    /// The try's end.
    pub fn ret(&self) -> (r: usize)
        ensures
            r == self.ret_view(),
    {
        self.ret
    }

    /// The try.
    pub fn tried(&self) -> (r: usize)
        ensures
            r == self.tried_view(),
    {
        self.tried
    }
}

/// A word's four bytes, low first, read back as the word.
proof fn lemma_le_word(w: u32)
    ensures
        ((((w & 0xFF) as u8) as u32) | ((((w >> 8) & 0xFF) as u8) as u32) << 8 | ((((w >> 16) & 0xFF) as u8) as u32) << 16
            | (((w >> 24) as u8) as u32) << 24) == w,
{
    assert(w & 0xFF <= 0xFF && (w >> 8) & 0xFF <= 0xFF && (w >> 16) & 0xFF <= 0xFF && w >> 24 <= 0xFF) by (bit_vector);
    assert(((w & 0xFF) as u8) as u32 == w & 0xFF);
    assert((((w >> 8) & 0xFF) as u8) as u32 == (w >> 8) & 0xFF);
    assert((((w >> 16) & 0xFF) as u8) as u32 == (w >> 16) & 0xFF);
    assert(((w >> 24) as u8) as u32 == w >> 24) by (bit_vector);
    assert(((w & 0xFF) | ((w >> 8) & 0xFF) << 8 | ((w >> 16) & 0xFF) << 16 | (w >> 24) << 24) == w) by (bit_vector);
}

/// `words` as bytes, little-endian.
fn le_bytes(words: &Vec<u32>) -> (bytes: Vec<u8>)
    requires
        words@.len() <= emit::EMIT_MAX,
    ensures
        bytes@.len() == 4 * words@.len(),
        check::le_words(bytes@) == words@,
{
    let mut bytes: Vec<u8> = Vec::with_capacity(4 * words.len());
    let mut i: usize = 0;
    while i < words.len()
        invariant
            i <= words@.len() <= emit::EMIT_MAX,
            bytes@.len() == 4 * i,
            forall|q: int| 0 <= q < i ==> #[trigger] check::le_word(bytes@, q) == words@[q],
        decreases words@.len() - i,
    {
        let w = words[i];
        let ghost b0 = bytes@;
        bytes.push((w & 0xFF) as u8);
        bytes.push(((w >> 8) & 0xFF) as u8);
        bytes.push(((w >> 16) & 0xFF) as u8);
        bytes.push((w >> 24) as u8);
        proof {
            lemma_le_word(w);
            assert forall|q: int| 0 <= q <= i implies #[trigger] check::le_word(bytes@, q) == words@[q] by {
                if q < i {
                    assert(check::le_word(bytes@, q) == check::le_word(b0, q));
                }
            }
        }
        i += 1;
    }
    assert(check::le_words(bytes@) =~= words@);
    bytes
}

/// The host architecture's anchored code for `p` (`emit::encode`), with
/// its proof (JS1, JS2, JS3; `Encoded`'s invariant); `None` on another
/// architecture or past `emit::EMIT_MAX` words. On x86-64 with the
/// `x86-jit` feature, [`encode_with_x64`]'s, which carries the x86-64
/// bytes the C API maps there.
fn encode(p: Program) -> (r: Option<Encoded>)
    requires
        p.wf(),
    ensures
        r matches Some(e) ==> e.prog_view() == p,
{
    if cfg!(all(target_arch = "x86_64", feature = "x86-jit")) {
        return encode_with_x64(p);
    }
    if !cfg!(target_arch = "aarch64") {
        return None;
    }
    let (words, heads, Ghost(g)) = match emit::encode(&p) {
        Some(e) => e,
        None => return None,
    };
    let bytes = le_bytes(&words);
    proof {
        validate::lemma_program_code(bytes@, p, heads@, g.0, g.1, g.2);
    }
    Some(Encoded { bytes, prog: p, heads, x64: None })
}

/// [`encode`]'s code for `p` on any architecture, with the x86-64
/// placement of the same operations (`emit::encode_x64`), which meets
/// [`x64_program_code`] (`Encoded`'s invariant); `None` past
/// `emit::EMIT_MAX` words or when memory for the bytes cannot be had.
fn encode_with_x64(p: Program) -> (r: Option<Encoded>)
    requires
        p.wf(),
    ensures
        r matches Some(e) ==> e.prog_view() == p,
{
    let (words, heads, xb, Ghost(g)) = match emit::encode_x64(&p) {
        Some(e) => e,
        None => return None,
    };
    let bytes = le_bytes(&words);
    proof {
        validate::lemma_program_code(bytes@, p, heads@, g.0, g.1, g.2);
        assert(check::cert(words@, op::a64_placed(g.3), g.1, p.width_spec()));
        assert(validate::a64_certified(g.3, p));
        validate::lemma_x64_program_code(xb@, p, heads@, g.3, g.2);
    }
    Some(Encoded { bytes, prog: p, heads, x64: Some(xb) })
}

/// The host architecture's find code for `p` (JF1), laid out as `x`
/// (`emit::plan_find`) and emitted by `emit::encode_find`, with its
/// proof (JS1, JS2, JS3; `EncodedFind`'s invariant); `None` on another
/// architecture. On x86-64 with the `x86-jit` feature,
/// [`encode_find_with_x64`]'s.
pub(crate) fn encode_find(p: Program, x: emit::FindPlan) -> (r: Option<EncodedFind>)
    requires
        p.wf(),
        emit::find_plan_ok(p, x),
    ensures
        r matches Some(e) ==> e.prog_view() == p,
{
    if cfg!(all(target_arch = "x86_64", feature = "x86-jit")) {
        return encode_find_with_x64(p, x);
    }
    if !cfg!(target_arch = "aarch64") {
        return None;
    }
    let (words, heads, ret, tried, Ghost(g)) = match emit::encode_find(&p, x) {
        Some(e) => e,
        None => return None,
    };
    let bytes = le_bytes(&words);
    proof {
        validate::lemma_find_program_code(bytes@, p, heads@, ret, tried, g.0, g.1, g.2, g.3, g.4);
    }
    Some(EncodedFind { bytes, prog: p, heads, ret, tried, x64: None })
}

/// [`encode_find`]'s code for `p` on any architecture, with the x86-64
/// placement of the same operations (`emit::find::encode_find_x64`),
/// which meets [`x64_find_program_code`] (`EncodedFind`'s invariant).
fn encode_find_with_x64(p: Program, x: emit::FindPlan) -> (r: Option<EncodedFind>)
    requires
        p.wf(),
        emit::find_plan_ok(p, x),
    ensures
        r matches Some(e) ==> e.prog_view() == p,
{
    let (words, heads, ret, tried, xb, Ghost(g)) = match emit::encode_find_x64(&p, x) {
        Some(e) => e,
        None => return None,
    };
    let bytes = le_bytes(&words);
    proof {
        validate::lemma_find_program_code(bytes@, p, heads@, ret, tried, g.0, g.1, g.2, g.3, g.4);
        assert(check::cert(words@, op::a64_placed(g.5), g.1, p.width_spec()));
        assert(validate::a64_certified(g.5, p));
        validate::lemma_x64_find_program_code(xb@, p, heads@, g.5, g.2, g.3, g.4);
    }
    Some(EncodedFind { bytes, prog: p, heads, ret, tried, x64: Some(xb) })
}

// ---- When a dense program's code pays (DN1.md, "When the code is made") ----

/// The instructions a dense walk takes for a unit it reads outside a
/// `memchr` run, in tenths: 12.1 (aarch64, the slope of the walk's
/// instructions over the units it reads, 12.04 to 12.17 on five patterns).
pub const WALK_UNIT: u64 = 121;

/// The instructions to lower, encode, check and map a dense program, per
/// byte of its code: at most 1,700 (aarch64), from the e-mail check's
/// 2.4 KB to 68 KB programs (1,561 to 1,702) and a word list's 0.5 KB to
/// 11 KB ones (1,503 to 1,548).
pub const BUILD_BYTE: u64 = 1700;

/// The instructions `a64`'s dispatch runs to branch on a unit's class,
/// where class `c` goes to `to[c]`: by equality (`cmp`, `b.eq` for each
/// class off the common target, then `b`) where `a64::equality` emits it
/// ([`a64::common_target`]), else down `a64::dispatch`'s search tree over
/// the runs of classes with one target ([`a64::target_runs`]; `cmp`,
/// `b.hs` a level, then `b`).
fn dispatch_cost(to: &Vec<a64::Label>) -> (r: u64)
    ensures
        r <= 19,
{
    if let Some((_, off)) = a64::common_target(to) {
        return (2 * off + 1) as u64;
    }
    let ranges = a64::target_runs(to).len();
    let mut depth: u64 = 0;
    let mut span: usize = 1;
    while span < ranges && depth < 9
        invariant
            ranges <= 256,
            1 <= span <= 512,
            depth <= 9,
        decreases 9 - depth,
    {
        span *= 2;
        depth += 1;
    }
    2 * depth + 1
}

/// The instructions a unit costs in block `b` of `p` (with `n` classes)
/// as `emit::encode` emits it (`a64::encode`'s words), in tenths, or
/// `None` where the walk takes the block's run with `memchr` (at most
/// three units leave it), which the code's scan does not beat. A block with a run costs what a unit in the
/// run does: its vector scan's 9 instructions and 3 a range
/// ([`a64::vector_ranges`]) for 16 units, or the unit-at-a-time loop's 6
/// and the dispatch on [`a64::run_targets`]. One without costs its step: 4
/// to load the class, the dispatch on [`a64::arm_targets`], the record's
/// two a slot and one, and 2 to advance.
fn block_cost(p: &Program, b: &Block, n: usize) -> (r: Option<u64>)
    requires
        n <= 256,
    ensures
        r matches Some(c) ==> c <= 6000,
{
    if b.run.len() == 0 {
        // The arms' targets are their indices, the default's one past.
        let mut arms: Vec<a64::Label> = Vec::new();
        while arms.len() < b.arms.len()
            invariant
                arms@.len() <= b.arms@.len(),
            decreases b.arms@.len() - arms@.len(),
        {
            arms.push(arms.len());
        }
        let to = a64::arm_targets(b, n, &arms, b.arms.len());
        let rec: u64 = match b.record {
            Some(_) => 2 * p.slots as u64 + 1,
            None => 0,
        };
        return Some(10 * (4 + dispatch_cost(&to) + rec + 2));
    }
    let mut exits: usize = 0;
    let mut u: usize = 0;
    while u < 256
        invariant
            u <= 256,
            exits <= u,
        decreases 256 - u,
    {
        let stays = has(&b.run, p.classes[u]);
        if !stays {
            exits += 1;
        }
        u += 1;
    }
    if exits <= 3 {
        return None;
    }
    if let Some((_, rs)) = a64::vector_ranges(p, b) {
        return Some(10 * (9 + 3 * rs.len() as u64) / 16);
    }
    Some(10 * (4 + dispatch_cost(&a64::run_targets(b, n, 1, 0)) + 2))
}

/// What the code for `p` saves against the walk, in tenths of an
/// instruction a unit: the mean over the blocks a search can enter
/// (`live`, `a64::reachable`'s) of [`WALK_UNIT`] less [`block_cost`],
/// with no knowledge of which blocks a subject spends its units in. 0 when
/// that is not above 0 (the e-mail check's, whose dispatch over 24 classes
/// costs 15 a unit) or the walk takes one of its blocks' runs with
/// `memchr`.
pub(crate) fn unit_saving(p: &Program, live: &Vec<bool>) -> (r: u64)
    ensures
        r <= WALK_UNIT,
{
    if p.blocks.len() > MAX_STATES {
        return 0;
    }
    let n = a64::class_count(p);
    let mut gain: u64 = 0;
    let mut loss: u64 = 0;
    let mut blocks: u64 = 0;
    let mut i: usize = 1;
    while i < p.blocks.len() && i < live.len()
        invariant
            p.blocks@.len() <= MAX_STATES,
            1 <= n <= 256,
            1 <= i,
            blocks < i,
            i <= MAX_STATES + 1,
            gain <= blocks * WALK_UNIT,
            loss <= blocks * 6000,
        decreases p.blocks@.len() - i,
    {
        if live[i] {
            match block_cost(p, &p.blocks[i], n) {
                None => return 0,
                Some(c) => {
                    if c < WALK_UNIT {
                        gain += WALK_UNIT - c;
                    } else {
                        loss += c - WALK_UNIT;
                    }
                    blocks += 1;
                },
            }
        }
        i += 1;
    }
    if blocks == 0 || gain <= loss {
        return 0;
    }
    let s = (gain - loss) / blocks;
    assert(s <= WALK_UNIT) by (nonlinear_arith)
        requires
            s as int == (gain - loss) as int / blocks as int,
            loss < gain,
            gain <= blocks * WALK_UNIT,
            blocks > 0,
    ;
    s
}

/// The units the walk reads, past each search's first [`CALL_UNITS`], before
/// a program of `code` bytes that saves `saving` tenths of an instruction a
/// unit ([`unit_saving`]) has saved what building it costs
/// ([`BUILD_BYTE`] a byte): `u64::MAX` (never) when it saves nothing.
// Verus specifies `/`, not `div_ceil`.
#[allow(clippy::manual_div_ceil)]
pub(crate) fn build_units(code: usize, saving: u64) -> (r: u64)
    requires
        saving <= WALK_UNIT,
    ensures
        saving == 0 ==> r == u64::MAX,
{
    if saving == 0 || code > 0xFFFF_FFFF {
        return u64::MAX;
    }
    let c = code as u64;
    let per: u64 = 10 * BUILD_BYTE;
    assert(c * per + saving <= 0xFFFF_FFFFu64 * 17000 + 121) by (nonlinear_arith)
        requires
            c <= 0xFFFF_FFFFu64,
            per == 17000,
            saving <= 121,
    ;
    (c * per + saving - 1) / saving
}


/// A search's code costs about 45 instructions more than its walk outside
/// the units they read (the call through [`Entry`] and its answer; aarch64,
/// 44 to 45 on three patterns), what about 8 units save at the 5.8 a unit
/// those patterns' code saves. In time the call costs less: the walk's
/// branches on each unit mispredict where the code's scan does not, so
/// the code pays from about 4 units (PHP's `preg_split` calls, which read
/// about 7: with 4 the split case runs 7% faster on aarch64 and 1 to 4%
/// on x86-64 than with 8, which on x86-64 is slower than no code; #1337).
/// Past a search's first `CALL_UNITS` units, the units its walk reads
/// count towards making the code ([`dense_walked`]).
pub(crate) const CALL_UNITS: usize = 4;

/// The units the walk reads for a dense program before it weighs the
/// program's code ([`unit_saving`], [`build_units`]: a lowering, and an
/// encoding where the code saves, at most a sixth of a build): as many as the
/// least code the encoder emits for a dense table (about 256 bytes) takes
/// to pay for its build at the most a unit can save, the walk's 12.1
/// instructions less the vector scan's 0.7.
pub(crate) const FIRST_LOOK: u64 = 256 * BUILD_BYTE * 10 / (WALK_UNIT - 7);

/// The units a search whose walk read `read` counts towards its program's
/// code: those past its first [`CALL_UNITS`], at most 2^32 - 1, so the
/// count stays below the units needed (at most 2^47) plus 2^32 for each
/// thread searching at once.
fn counted(read: usize) -> (r: u64)
    ensures
        r as int == if read <= CALL_UNITS {
            0
        } else if read - CALL_UNITS > u32::MAX {
            u32::MAX as int
        } else {
            read - CALL_UNITS
        },
{
    if read <= CALL_UNITS {
        0
    } else if read - CALL_UNITS > u32::MAX as usize {
        u32::MAX as u64
    } else {
        (read - CALL_UNITS) as u64
    }
}

/// A program's count once a search adds `add` ([`counted`]) to the
/// `before` its walks had counted: their sum, held at `u64::MAX`.
fn total(before: u64, add: u64) -> (r: u64)
    ensures
        r as int == if before + add > u64::MAX {
            u64::MAX as int
        } else {
            before + add
        },
{
    if before > u64::MAX - add {
        u64::MAX
    } else {
        before + add
    }
}

/// What [`dense_walked`] does with a dense program once its walks have
/// counted some units.
enum Tier {
    /// Nothing yet.
    Wait,
    /// Weigh the program's code ([`weigh`]), then decide again.
    Weigh,
    /// Never make the code, and stop counting.
    Refuse,
    /// Make the code.
    Make,
}

/// What a program whose walks have counted `units` does, with `need` the
/// units its code waits for once weighed ([`weigh`]; `None` when not yet
/// weighed): it waits below [`FIRST_LOOK`], with no weighing; then it is
/// weighed once; code that never pays (`u64::MAX`) is refused; and the code
/// is made once the units reach its need. With `eager` (a fuzzing build,
/// whose searches are too few and too short for any program to pay:
/// fuzz-diff's read at most about 8,200 units a pattern) the first walk
/// makes the code, so fuzz-diff runs it against libpcre2.
fn tier(units: u64, need: Option<u64>, eager: bool) -> (r: Tier)
    ensures
        eager ==> r == Tier::Make,
        !eager && units < FIRST_LOOK ==> r == Tier::Wait,
        !eager && units >= FIRST_LOOK ==> r == match need {
            None => Tier::Weigh,
            Some(n) => if n == u64::MAX {
                Tier::Refuse
            } else if units >= n {
                Tier::Make
            } else {
                Tier::Wait
            },
        },
{
    if eager {
        return Tier::Make;
    }
    if units < FIRST_LOOK {
        return Tier::Wait;
    }
    match need {
        None => Tier::Weigh,
        Some(n) => if n == u64::MAX {
            Tier::Refuse
        } else if units >= n {
            Tier::Make
        } else {
            Tier::Wait
        },
    }
}

/// The units the code for `d`'s forward table, unanchored or `anchored`,
/// waits for ([`build_units`]): `u64::MAX` (never) when the table does not
/// lower, its code saves nothing a unit ([`unit_saving`], over the blocks
/// a search can enter), or the architecture has no encoder for it.
fn weigh(d: &dense::Dense, anchored: bool) -> (r: u64) {
    let p = match d.lowered(anchored) {
        Some(p) => p,
        None => return u64::MAX,
    };
    let saving = unit_saving(&p, &a64::reachable(&p));
    if saving == 0 {
        return u64::MAX;
    }
    match encode(p) {
        Some(e) => build_units(e.bytes().len(), saving),
        None => u64::MAX,
    }
}

/// The program for `d`'s forward table, unanchored or `anchored`, with its
/// code and block starts, for the mapper: `None` when it does not lower or
/// the architecture has no encoder for it.
fn dense_code(d: &dense::Dense, anchored: bool) -> (r: Option<Encoded>) {
    encode(d.lowered(anchored)?)
}

/// The program `op` lowers to, with its code and block starts, for the
/// mapper: `None` when it does not lower or the architecture has no
/// encoder for it. Verified, so `lower`'s ensures discharges `encode`'s
/// `p.wf()`, which `Encoded`'s invariant rests on.
fn onepass_code(op: &OnePass) -> (r: Option<Encoded>) {
    encode(lower(op)?)
}

/// The find code (JF1) for `op`'s program, for the mapper: the program is
/// `made`'s, the anchored code's, when it was made in this call (the table
/// lowers once), else `op` lowered; the code is the smaller of the
/// program's and its [`scan_ordered`] renaming's ([`smaller_find`]).
/// `None` when it does not lower or the architecture has no encoder for
/// it. Verified, as `onepass_code` is, so `lower`'s ensures or `Encoded`'s
/// invariant discharges the `p.wf()` that `scan_ordered`, `smaller_find`,
/// `emit::plan_find` and `encode_find` require, which `EncodedFind`'s
/// invariant rests on.
fn find_code(op: &OnePass, made: Option<Encoded>) -> (r: Option<EncodedFind>) {
    let p = match made {
        Some(e) => e.into_prog(),
        None => lower(op)?,
    };
    match scan_ordered(&p) {
        Some(q) => smaller_find(p, q),
        None => match emit::plan_find(&p) {
            Some(x) => encode_find(p, x),
            None => None,
        },
    }
}

} // verus!

// The program's looks and slots are OP1's, and its slot widths are the
// ones the checker admits stores below (`Program::width`), so a slot array
// of the program's width holds every store checked code makes.
const _: () = assert!(
    LOOK_START == onepass::LOOK_START
        && LOOK_END == onepass::LOOK_END
        && LOOK_START_LINE == onepass::LOOK_START_LINE
        && LOOK_END_LINE == onepass::LOOK_END_LINE
        && LOOK_WORD == onepass::LOOK_WORD
        && LOOK_NOT_WORD == onepass::LOOK_NOT_WORD
        && SLOTS == onepass::SLOTS
        && WIDE == onepass::WIDE
        && check::SLOTS as usize == SLOTS
        && check::WIDE as usize == WIDE
);

/// The machine ABI every encoder's code has: `subject` and `len`, the
/// start `at` (at most `len`), the output slots `out` (all [`UNSET`] on
/// entry; the last match's on return), the path's slots `path` (all
/// [`UNSET`] on entry), the program's class table, the initial result
/// (`usize::MAX`), and the [`CODE_DATA`] tables. It returns the match's end, or
/// `usize::MAX` for none. The code is a leaf that uses no stack, and its
/// entry is its first byte.
pub type Entry = extern "C" fn(
    subject: *const u8,
    len: usize,
    at: usize,
    out: *mut usize,
    path: *mut usize,
    classes: *const u8,
    found: usize,
    word: *const u8,
) -> usize;

/// The code's constant data, read-only and shared by every program: the
/// units `\b` counts as word units (bytes 0 to 255: 1, as OP1's
/// `is_word`), then each unit value 16 times (from byte 256 + 16u), the
/// vector runs' range constants. Data, so no pattern unit is an immediate
/// in the code.
#[derive(Debug)]
#[repr(C, align(16))]
pub struct Tables(pub [u8; 256 + 16 * 256]);

/// The one [`Tables`] (the [`Entry`] ABI's `word`).
pub static CODE_DATA: Tables = Tables(word_table());

// `b` is below 256.
#[allow(clippy::cast_possible_truncation)]
const fn word_table() -> [u8; 256 + 16 * 256] {
    let mut t = [0u8; 256 + 16 * 256];
    let mut b = 0;
    while b < 256 {
        let u = b as u8;
        if u.is_ascii_alphanumeric() || u == b'_' {
            t[b] = 1;
        }
        let mut k = 0;
        while k < 16 {
            t[256 + 16 * b + k] = u;
            k += 1;
        }
        b += 1;
    }
    t
}

// The native code traits are declared inside verus! so the C API's
// implementations are verified: each checks the slot-array width its
// code's call requires (`exec.rs`, CX1). Verus knows no `UnwindSafe`
// bound; the structures holding the code are not unwind safe anyway (their
// `dyn Mapper`), and the C API catches panics with `AssertUnwindSafe`.
verus! {

/// Native code for one program, made executable by the C API.
pub trait Native: Send + Sync + Debug {
    /// [`interpret`]`(program, subject, at, out)`, run as machine code, for
    /// a program of width [`SLOTS`] ([`Program::width`]). `out` is all
    /// [`UNSET`] on entry. A wider program's code answers `None` here: its
    /// searches call [`Native::search_wide`].
    fn search(&self, subject: &[u8], at: usize, out: &mut [usize; SLOTS]) -> Option<usize>;
    /// [`Native::search`] with [`WIDE`] slots, for a program of any width.
    fn search_wide(&self, subject: &[u8], at: usize, out: &mut [usize; WIDE]) -> Option<usize>;
}

} // verus!

/// For the tests' checks: `n`'s search with the slot array of a one-pass
/// search of width `N` ([`Native::search`] or [`Native::search_wide`],
/// as `run_table` picks); a width that is neither answers `None`.
#[cfg(any(test, feature = "test-util"))]
#[inline(always)]
pub(crate) fn search_n<const N: usize>(
    n: &dyn Native,
    subject: &[u8],
    at: usize,
    out: &mut [usize; N],
) -> Option<usize> {
    if let Ok(o) = <&mut [usize; SLOTS]>::try_from(&mut out[..]) {
        n.search(subject, at, o)
    } else if let Ok(o) = <&mut [usize; WIDE]>::try_from(&mut out[..]) {
        n.search_wide(subject, at, o)
    } else {
        None
    }
}

verus! {

/// What a find program (`emit::encode_find`) answers: the leftmost match
/// (`start..end`, its slots in `out`), no match from the start, or that
/// no position before `Resume`'s matches and the rest is not searched.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Found {
    /// The leftmost match.
    Hit {
        /// Its start.
        start: usize,
        /// Its end.
        end: usize,
    },
    /// No match starts at or after the search's start.
    Miss,
    /// No match starts before this position, which the search did not try.
    Resume(usize),
}

/// Native code for one program's unanchored search (JF1), made executable
/// by the C API.
pub trait NativeFind: Send + Sync + Debug {
    /// The search from `at`, run as machine code, for a program of width
    /// [`SLOTS`]: `out` (all [`UNSET`] on entry) holds a hit's slots. A
    /// wider program's code answers [`Found::Resume`] at `at` here, as
    /// a search it did not try: its searches call [`NativeFind::find_wide`].
    fn find(&self, subject: &[u8], at: usize, out: &mut [usize; SLOTS]) -> Found;
    /// [`NativeFind::find`] with [`WIDE`] slots, for a program of any width.
    fn find_wide(&self, subject: &[u8], at: usize, out: &mut [usize; WIDE]) -> Found;
    /// [`NativeFind::find`]'s search as the code answers it: the end it
    /// returns and path slot 0 after it. All ones twice is [`Found::Miss`],
    /// all ones then a position [`Found::Resume`] there, and anything else
    /// [`Found::Hit`] from the slot to the end. Two words, so the answer
    /// comes back in registers (the fast route's search,
    /// `linear::run_find`).
    fn find_ends(&self, subject: &[u8], at: usize, out: &mut [usize; SLOTS]) -> (usize, usize);
}

} // verus!

/// For the tests' checks: `n`'s find with the slot array of a one-pass
/// search of width `N` ([`NativeFind::find`] or [`NativeFind::find_wide`]),
/// as [`search_n`].
#[cfg(any(test, feature = "test-util"))]
#[inline(always)]
pub(crate) fn find_n<const N: usize>(
    n: &dyn NativeFind,
    subject: &[u8],
    at: usize,
    out: &mut [usize; N],
) -> Found {
    if let Ok(o) = <&mut [usize; SLOTS]>::try_from(&mut out[..]) {
        n.find(subject, at, o)
    } else if let Ok(o) = <&mut [usize; WIDE]>::try_from(&mut out[..]) {
        n.find_wide(subject, at, o)
    } else {
        Found::Resume(at)
    }
}

verus! {

/// A VM program's native attempt (the backtracking JIT, layer 1:
/// `btemit`), made executable by the C API from a `btcall::BtEncoded`,
/// whose invariant is `btcall::bt_program_code` of the words it maps.
pub trait NativeBt: Send + Sync + Debug {
    /// The search from `at` to the block's last start over `window` (one
    /// attempt when the last start is `at`), with the block (the call's
    /// words, the variables and the data, `btcall::bt_block0`) and the frame
    /// region (whole frames from its start) the caller's: status 0 for no
    /// match, 1 for a match (its end, start, slots and attempt's start in
    /// the block), 3 for a unit of the bail class read (every start before
    /// the block's `B_AT` failing, that one not decided), 2 for a bail (any
    /// limit, a full frame region, or a call the code cannot take), when
    /// the VM searches. On 0, 1 or 3 the answer is the state model's
    /// (`btcall::bt_searched`, through `btcall::lemma_bt_native`). For a
    /// UTF program, status 3's claim on the starts before `B_AT` is proved
    /// for `nonutf(p)` at layer 1 (`btnative::searched`); for the program
    /// itself it needs the UTF bridge over those starts, #835 PR 7's.
    fn attempt(
        &self,
        window: &[u8],
        at: usize,
        block: &mut Vec<u64>,
        frames: &mut Vec<u64>,
    ) -> usize;
}

/// Makes encoder output executable (the C API's): `None` when the host
/// refuses executable memory.
pub trait Mapper: Sync {
    /// Maps `code`, the anchored code [`encode`] built and proved for its
    /// program (`Encoded`'s invariant: JS1, JS2, JS3), with the program's
    /// class table.
    fn map(&self, code: &Encoded) -> Option<NativeCode>;
    /// Maps `code`, the find code [`encode_find`] built and proved for its
    /// program (`EncodedFind`'s invariant: JS1, JS2, JS3), as
    /// [`map`](Mapper::map) does.
    fn map_find(&self, code: &EncodedFind) -> Option<NativeFindCode>;
    /// Maps `code`, `btemit::emit`'s for the VM program `prog`, whose
    /// invariant proves its bytes certified and the encoder's code for
    /// `prog` (`btcall::BtEncoded`), with no check. A mapper without the
    /// backtracking JIT maps none.
    fn map_bt(
        &self,
        code: &btcall::BtEncoded,
        prog: &crate::vm::Program<u8>,
    ) -> Option<NativeBtCode> {
        let _ = (code, prog);
        None
    }
}

// The mapped code is boxed here, behind these three structs, so that a
// mapper in another crate never names `dyn Native`, `dyn NativeFind` or
// `dyn NativeBt`: Verus 0.2026.11.02 refuses `dyn` of a trait from another
// crate in a verified signature (#1201), and the C API's mapper is
// verified. Each is the box and nothing else.

/// A [`Mapper::map`] result: native code for one program.
#[derive(Debug)]
pub struct NativeCode(Box<dyn Native>);

impl NativeCode {
    /// Boxes `code`.
    pub fn new<T: Native + 'static>(code: T) -> (r: NativeCode) {
        NativeCode(Box::new(code))
    }

    /// The code.
    pub fn get(&self) -> (r: &dyn Native) {
        &*self.0
    }

    /// The box.
    pub fn into_box(self) -> (r: Box<dyn Native>) {
        self.0
    }
}

/// A [`Mapper::map_find`] result: native find code for one program.
#[derive(Debug)]
pub struct NativeFindCode(Box<dyn NativeFind>);

impl NativeFindCode {
    /// Boxes `code`.
    pub fn new<T: NativeFind + 'static>(code: T) -> (r: NativeFindCode) {
        NativeFindCode(Box::new(code))
    }

    /// The code.
    pub fn get(&self) -> (r: &dyn NativeFind) {
        &*self.0
    }

    /// The box.
    pub fn into_box(self) -> (r: Box<dyn NativeFind>) {
        self.0
    }
}

/// A [`Mapper::map_bt`] result: native backtracking code for one program.
#[derive(Debug)]
pub struct NativeBtCode(Box<dyn NativeBt>);

impl NativeBtCode {
    /// Boxes `code`.
    pub fn new<T: NativeBt + 'static>(code: T) -> (r: NativeBtCode) {
        NativeBtCode(Box::new(code))
    }

    /// The code.
    pub fn get(&self) -> (r: &dyn NativeBt) {
        &*self.0
    }

    /// The box.
    pub fn into_box(self) -> (r: Box<dyn NativeBt>) {
        self.0
    }
}

/// The mapper `pcre2_jit_compile` gave a pattern ([`Linear::jit`]), kept
/// for the native code its searches make ([`native_of`],
/// [`dense_walked`]).
#[derive(Clone, Copy)]
pub(super) struct Jit(&'static dyn Mapper);

/// The automaton's native code ([`Built`]'s cells, `super::cells_of`).
#[derive(Debug)]
pub(super) struct NativeCells {
    /// The mapper `pcre2_jit_compile` gave, the pattern's
    /// ([`Linear::jit`]).
    pub(super) jit: OnceLock<Jit>,
    /// The one-pass table's native code, made after `pcre2_jit_compile` by
    /// the search that runs the table the `ENTRY_WINDOW`th time or the
    /// call that decides the one-pass entry, whichever comes first
    /// ([`native_of`], `run_table`); `None` inside when the lowering, the
    /// architecture or the host refused it.
    pub(super) native: OnceLock<Option<Box<dyn Native>>>,
    /// The one-pass table's unanchored search as native code (JF1), made
    /// with [`NativeCells::native`] for a pattern whose matches need not
    /// start at the start offset; `None` inside when it was not made.
    pub(super) native_find: OnceLock<Option<Box<dyn NativeFind>>>,
    /// The dense DFA's forward tables as native code, for a search that
    /// starts in a search from 0's start entry, unanchored and anchored: each made after `pcre2_jit_compile` once the
    /// walk has read enough units for it to pay ([`dense_walked`]); `None`
    /// inside when it never would, or was refused.
    pub(super) dense_native: [OnceLock<Option<Box<dyn Native>>>; 2],
    /// The units the walk has read for each of `dense_native`, past each
    /// search's first [`CALL_UNITS`], while it was not made.
    pub(super) dense_units: [AtomicU64; 2],
    /// The units each of `dense_native` waits for, once the walk has read
    /// [`FIRST_LOOK`] ([`build_units`]).
    pub(super) dense_need: [OnceLock<u64>; 2],
    /// Not 0 while a thread weighs or makes `dense_native`: a search that
    /// finds it so leaves that step to a later search rather than wait
    /// (#1258). Only a routing hint, as the counts.
    pub(super) dense_busy: AtomicU32,
}

/// The native code for `op`, `built`'s one-pass table, once
/// `pcre2_jit_compile` has asked for native code ([`Linear::jit`]): made by
/// the search that runs the table the `ENTRY_WINDOW`th time after that, or
/// by the call that decides the one-pass entry (`Linear::ask_entry`),
/// whichever comes first (`linear::table_code_due`), so a pattern matched
/// a few times (PHP's compile row) pays for no code.
/// `None` when no JIT was asked for, or the lowering, the architecture or
/// the host refused it. Out of line: `run_table` reads the mapper and the
/// code itself, and calls this only when a mapper was given, the code is
/// not made yet, and it is due.
///
/// When the table's code is made, the unanchored search's code (JF1) is
/// made with it ([`table_code`]), for a pattern that may have it
/// (`Linear::finds_unanchored`), and then the one-pass entry opens
/// (`Linear::set_entry`).
#[cold]
#[inline(never)]
pub(super) fn native_of<'b>(lin: &Linear, built: &'b Built, op: &OnePass) -> Option<&'b dyn Native>
    requires
        *built == super::built_of(lin),
{
    let cells = super::cells_of(built);
    let mapper = match cells.jit.get() {
        Some(j) => j.0,
        None => return None,
    };
    let unanchored = lin.finds_unanchored(built);
    let native = match crate::lazy::get_or_init(&cells.native, || table_code(lin, cells, op, mapper, unanchored)) {
        Some(n) => &**n,
        None => return None,
    };
    let find = crate::lazy::get_or_init(&cells.native_find, || find_native(op, mapper, unanchored, None)).is_some();
    lin.set_entry(built, find);
    Some(native)
}

/// The one-pass table's native code ([`native_of`]'s build): `op`
/// lowered once and mapped, noted on `lin` once made, and with it the
/// unanchored search's code from the same lowering ([`find_native`]).
fn table_code(
    lin: &Linear,
    cells: &NativeCells,
    op: &OnePass,
    mapper: &'static dyn Mapper,
    unanchored: bool,
) -> Option<Box<dyn Native>> {
    let code = match onepass_code(op) {
        Some(code) => code,
        None => return None,
    };
    let made = match mapper.map(&code) {
        Some(n) => n.into_box(),
        None => return None,
    };
    lin.note_code();
    let _ = crate::lazy::get_or_init(&cells.native_find, move || find_native(op, mapper, unanchored, Some(code)));
    Some(made)
}

/// The unanchored search's native code (JF1) for `op`, for a pattern whose
/// searches are `unanchored`, from `made`'s program when the anchored code
/// was lowered in this call ([`find_code`]); `None` for any other pattern,
/// or when the lowering, the architecture or the host refused it.
fn find_native(
    op: &OnePass,
    mapper: &'static dyn Mapper,
    unanchored: bool,
    made: Option<Encoded>,
) -> Option<Box<dyn NativeFind>> {
    if !unanchored {
        return None;
    }
    match find_code(op, made) {
        Some(code) => match mapper.map_find(&code) {
            Some(n) => Some(n.into_box()),
            None => None,
        },
        None => None,
    }
}

/// Whether `run_dense`'s search of `d`, `built`'s dense DFA, from `from`
/// runs the forward table's native code once it is made: after
/// `pcre2_jit_compile` (a mapper), when its walk starts in the entry the
/// code was lowered from ([`dense::Dense::native_start`]).
#[inline(always)]
pub(super) fn dense_runs(built: &Built, d: &dense::Dense, subject: &[u8], from: usize, anchored: bool) -> (r: bool)
    requires
        d.wf(),
        from <= subject@.len(),
{
    super::cells_of(built).jit.get().is_some() && d.native_start(subject, from, anchored)
}

/// [`dense_walked`] for a search whose walk read `read` units: a walk of
/// at most [`CALL_UNITS`] counts nothing, so it leaves the count's
/// decisions to a later walk, until the count reaches [`FIRST_LOOK`], where
/// they are made; such a walk pays no call. A fuzzing build calls it for
/// every walk, so that its first walk makes the code ([`tier`]).
#[inline(always)]
pub(super) fn dense_count(built: &Built, d: &dense::Dense, anchored: bool, read: usize) {
    let k: usize = if anchored { 1 } else { 0 };
    if cfg!(fuzzing) || read > CALL_UNITS || super::cells_of(built).dense_units[k].load(Ordering::Relaxed) >= FIRST_LOOK {
        dense_walked(built, d, anchored, read);
    }
}

/// Counts the `read` units a search (`run_dense`, one that starts in a
/// search from 0's start entry) walked in the
/// forward table of `d`, `built`'s dense DFA, unanchored or `anchored`,
/// once `pcre2_jit_compile` has asked for native code and while the code is
/// not made ([`counted`]), and makes it once they have paid for it
/// ([`tier`]): past [`FIRST_LOOK`] units the program is weighed once
/// ([`weigh`]), and the code is made once the units reach the need, so
/// a program forgoes at most about its build in walks before it, and one
/// searched less pays for no code. A program whose code saves nothing, or
/// whose start is a run (a run's `memchr` is faster than the encoder's
/// scan), or that the lowering, the architecture or the host refused, is
/// never made, and counting stops. A pattern searched only for groups pays
/// for neither the dense DFA nor its code; one with a prefilter builds the
/// DFA (the exec gate walks it with restarts) but makes no unanchored
/// code.
pub(super) fn dense_walked(built: &Built, d: &dense::Dense, anchored: bool, read: usize) {
    let cells = super::cells_of(built);
    let mapper = match cells.jit.get() {
        Some(j) => j.0,
        None => return,
    };
    let k: usize = if anchored { 1 } else { 0 };
    let made = &cells.dense_native[k];
    if made.get().is_some() {
        return;
    }
    let add = counted(read);
    // A search that counts nothing only reads: an atomic add of 0 would
    // still take the line for writing on every short search.
    let count = &cells.dense_units[k];
    let before = if add == 0 {
        count.load(Ordering::Relaxed)
    } else {
        count.fetch_add(add, Ordering::Relaxed)
    };
    let units = total(before, add);
    let need = &cells.dense_need[k];
    let eager = cfg!(fuzzing);
    let weighed = match need.get() {
        Some(n) => Some(*n),
        None => None,
    };
    let t = match tier(units, weighed, eager) {
        // Another thread weighing or making the code: a later search
        // weighs (#1258).
        Tier::Weigh => if cells.dense_busy.fetch_add(1, Ordering::Relaxed) == 0 {
            let n = *crate::lazy::get_or_init(need, || weigh(d, anchored));
            cells.dense_busy.store(0, Ordering::Relaxed);
            tier(units, Some(n), eager)
        } else {
            Tier::Wait
        },
        t => t,
    };
    match t {
        Tier::Refuse => {
            let _ = crate::lazy::set(made, None);
        },
        // As for the weight: a later search makes it.
        Tier::Make => if cells.dense_busy.fetch_add(1, Ordering::Relaxed) == 0 {
            let _ = crate::lazy::get_or_init(made, || dense_native(d, anchored, mapper));
            cells.dense_busy.store(0, Ordering::Relaxed);
        },
        Tier::Wait | Tier::Weigh => {},
    }
}

/// The native code for `d`'s forward table, unanchored or `anchored`
/// ([`dense_walked`]'s build): `None` when the lowering, the architecture
/// or the host refused it.
fn dense_native(d: &dense::Dense, anchored: bool, mapper: &'static dyn Mapper) -> Option<Box<dyn Native>> {
    match dense_code(d, anchored) {
        Some(code) => match mapper.map(&code) {
            Some(n) => Some(n.into_box()),
            None => None,
        },
        None => None,
    }
}

impl Linear {
    /// Records `mapper` for this pattern's native code
    /// (`pcre2_jit_compile`), and builds nothing: the automaton waits for
    /// the first search, as without a JIT, and the one-pass table for the
    /// `ENTRY_WINDOW`th capture search. The table's native code, and the
    /// one-pass entry's, are made by the `ENTRY_WINDOW`th search that runs
    /// the table or the call that decides the entry ([`native_of`]), and the dense
    /// DFA's once its walks have paid for it ([`dense_walked`]).
    ///
    /// The mapper goes on the Linear, and into the automaton if that is
    /// built; one built later takes it from the Linear. An automaton built
    /// while this runs may miss it, which leaves the pattern without native
    /// code, with the same results (JS8): upstream's `pcre2_jit_compile`
    /// writes the compiled pattern, so its callers do not run it while
    /// another thread matches the pattern.
    pub(crate) fn jit(&self, mapper: &'static dyn Mapper) {
        let _ = crate::lazy::set(&self.jit, Jit(mapper));
        match self.regex.get() {
            Some(Some(b)) => {
                let _ = crate::lazy::set(&super::cells_of(b).jit, Jit(mapper));
            },
            _ => {},
        }
        self.publish_ready();
    }
}

} // verus!

impl Debug for Encoded {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        f.debug_struct("Encoded")
            .field("words", &(self.bytes.len() / 4))
            .finish_non_exhaustive()
    }
}

impl Debug for EncodedFind {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        f.debug_struct("EncodedFind")
            .field("words", &(self.bytes.len() / 4))
            .finish_non_exhaustive()
    }
}

impl Debug for Jit {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        f.write_str("Jit")
    }
}

/// For the C API's tests: whether a search of `re` has asked for its
/// one-pass table's native code ([`native_of`]), `None` when none has, and
/// whether it was mapped.
#[cfg(any(test, feature = "test-util"))]
pub fn onepass_native(re: &crate::Regex) -> Option<bool> {
    let built = re.program().linear()?.regex()?;
    built.code.native.get().map(Option::is_some)
}

/// For the C API's tests: the one-pass entry's kind once it is open
/// (`Linear::native_entry`), whether it is decided (`Linear::ask_entry`),
/// and whether the automaton is built; none of it builds anything.
#[cfg(any(test, feature = "test-util"))]
pub fn entry_state(re: &crate::Regex) -> (Option<u8>, bool, bool) {
    re.program().linear().map_or((None, false, false), |l| {
        (
            l.native_entry.get().map(|k| match *k {
                5 => 3,
                6 => 1,
                k => k,
            }),
            l.entry_done.get().is_some(),
            l.regex.get().is_some(),
        )
    })
}

/// For the C API's tests: whether `re`'s dense DFA was built (`None`: no
/// build yet; `Some(false)`: the build gave none).
#[cfg(any(test, feature = "test-util"))]
pub fn dense_built(re: &crate::Regex) -> Option<bool> {
    re.program()
        .linear()
        .and_then(|lin| lin.regex())
        .and_then(|built| built.dense.get().map(Option::is_some))
}

/// For the C API's tests: the next search that walks each of `re`'s dense
/// programs makes its native code, whatever the code saves
/// ([`dense_walked`]), unless one was made or refused before.
#[cfg(any(test, feature = "test-util"))]
pub fn make_dense_next(re: &crate::Regex) {
    if let Some(built) = re.program().linear().and_then(|lin| lin.regex()) {
        for k in 0..2 {
            built.code.dense_units[k].fetch_max(FIRST_LOOK, Ordering::Relaxed);
            let _ = crate::lazy::set(&built.code.dense_need[k], 0);
        }
    }
}

/// For the C API's tests: whether each of `re`'s dense programs,
/// unanchored and anchored, has native code.
#[cfg(any(test, feature = "test-util"))]
pub fn dense_made(re: &crate::Regex) -> [bool; 2] {
    re.program()
        .linear()
        .and_then(|lin| lin.regex())
        .map_or([false; 2], |built| {
            built
                .code
                .dense_native
                .each_ref()
                .map(|c| matches!(c.get(), Some(Some(_))))
        })
}

/// For the C API's tests: for each start of `subject`, the native code's
/// search against the table's ([`OnePass::search`]) and the program's
/// ([`interpret`]). `Ok(None)` when the pattern has no table or no native
/// code; `Err` names the first start where they differ.
#[cfg(any(test, feature = "test-util"))]
pub fn check_native(
    re: &crate::Regex,
    mapper: &'static dyn Mapper,
    subject: &[u8],
) -> Result<Option<usize>, String> {
    let Some(lin) = re.program().linear() else {
        return Ok(None);
    };
    lin.jit(mapper);
    let Some(built) = lin.regex() else {
        return Ok(None);
    };
    let Some(op) = super::built_table(lin, built, true).flatten() else {
        return Ok(None);
    };
    let Some(native) = native_of(lin, built, op) else {
        return Ok(None);
    };
    let p = lower(op).ok_or("lowered once, not twice")?;
    if p.width() == SLOTS {
        check_native_at::<SLOTS>(op, &p, native, subject)
    } else {
        check_native_at::<WIDE>(op, &p, native, subject)
    }
}

/// [`check_native`] with the slot arrays of the program's width `N`.
#[cfg(any(test, feature = "test-util"))]
fn check_native_at<const N: usize>(
    op: &OnePass,
    p: &Program,
    native: &dyn Native,
    subject: &[u8],
) -> Result<Option<usize>, String> {
    for at in 0..=subject.len() {
        let mut want = [UNSET; N];
        let mut mid = [UNSET; N];
        let mut got = [UNSET; N];
        let e_want = op.search(subject, at, &mut want);
        let e_mid = interpret(p, subject, at, &mut mid);
        let e_got = search_n(native, subject, at, &mut got);
        let n = op.slots;
        let same =
            |e: Option<usize>, s: &[usize; N]| e == e_want && (e.is_none() || s[..n] == want[..n]);
        if !same(e_mid, &mid) || !same(e_got, &got) {
            return Err(format!(
                "at {at} of {:?}: table {e_want:?} {:?}, program {e_mid:?} {:?}, native {e_got:?} {:?}",
                String::from_utf8_lossy(subject),
                &want[..n],
                &mid[..n],
                &got[..n]
            ));
        }
    }
    Ok(Some(subject.len() + 1))
}

/// For the C API's tests: for each start of `subject`, the native code of
/// `re`'s dense DFA's forward table, lowered for an anchored and an
/// unanchored search ([`lower_dense`]), against the table's walk
/// (`dense::Table::search_fwd`) and the program's ([`interpret`]): the end,
/// and whether the match took the final newline (slot 0). `Ok(None)` when
/// the pattern has no dense DFA or no program lowers or maps; `Err` names
/// the first start where they differ.
#[cfg(any(test, feature = "test-util"))]
pub fn check_native_dense(
    re: &crate::Regex,
    mapper: &dyn Mapper,
    subject: &[u8],
) -> Result<Option<usize>, String> {
    let Some(lin) = re.program().linear() else {
        return Ok(None);
    };
    if lin.regex().is_none() {
        return Ok(None);
    }
    let Some(d) = lin
        .hir_again()
        .and_then(|hir| dense::build(&hir, lin.facts.newline, lin.facts.synthetic))
    else {
        return Ok(None);
    };
    let mut searched = None;
    for k in 0..12 {
        let anchored = k >= dense::KINDS;
        let Some(p) = lower_dense(&d.fwd, k, d.newline) else {
            continue;
        };
        let Some(code) = encode(p) else {
            return Ok(None);
        };
        let p = code.prog();
        let Some(native) = mapper.map(&code).map(NativeCode::into_box) else {
            return Ok(None);
        };
        for at in 0..=subject.len() {
            // The program is for the starts of kind `k`.
            let kind = if at == 0 {
                dense::K_TEXT
            } else {
                dense::kind_of(subject[at - 1], d.newline)
            };
            if kind != k % dense::KINDS {
                continue;
            }
            let want =
                match d
                    .fwd
                    .search_fwd(subject, at, d.fwd.starts[k], usize::MAX, d.newline, &mut 0)
                {
                    dense::Walk::End(m) => m,
                    dense::Walk::Restart(_) => return Err("a restart not asked for".into()),
                };
            let mut mid = [UNSET; SLOTS];
            let e_mid = interpret(p, subject, at, &mut mid).map(|e| (e, mid[0] != UNSET));
            let mut got = [UNSET; SLOTS];
            let e_got = native
                .search(subject, at, &mut got)
                .map(|e| (e, got[0] != UNSET));
            if e_mid != want || e_got != want {
                return Err(format!(
                    "at {at} of {:?} (anchored {anchored}): table {want:?}, program {e_mid:?}, native {e_got:?}",
                    String::from_utf8_lossy(subject)
                ));
            }
        }
        searched = Some(searched.unwrap_or(0) + subject.len() + 1);
    }
    Ok(searched)
}

/// For the C API's tests: for each start of `subject`, the unanchored
/// search's native code (JF1) against the leftmost match by tries (the
/// table's anchored search, [`OnePass::search`], at each position in
/// turn): the same match and slots, no match, or a resume before which no
/// position matches. `Ok(None)` when the pattern has no such code; `Err`
/// names the first start where they differ.
#[cfg(any(test, feature = "test-util"))]
pub fn check_native_find(
    re: &crate::Regex,
    mapper: &'static dyn Mapper,
    subject: &[u8],
) -> Result<Option<(usize, usize)>, String> {
    let Some(lin) = re.program().linear() else {
        return Ok(None);
    };
    lin.jit(mapper);
    let Some(built) = lin.regex() else {
        return Ok(None);
    };
    let Some(op) = super::built_table(lin, built, true).flatten() else {
        return Ok(None);
    };
    native_of(lin, built, op);
    let Some(native) = built.code.native_find.get().and_then(|n| n.as_deref()) else {
        return Ok(None);
    };
    if op.slots <= SLOTS {
        check_native_find_at::<SLOTS>(op, native, subject)
    } else {
        check_native_find_at::<WIDE>(op, native, subject)
    }
}

/// [`check_native_find`] with slot arrays of `N` slots, the table's width.
#[cfg(any(test, feature = "test-util"))]
fn check_native_find_at<const N: usize>(
    op: &OnePass,
    native: &dyn NativeFind,
    subject: &[u8],
) -> Result<Option<(usize, usize)>, String> {
    let n = op.slots;
    let mut resumed = 0;
    for at in 0..=subject.len() {
        let want = (at..=subject.len()).find_map(|q| {
            let mut s = [UNSET; N];
            op.search(subject, q, &mut s).map(|e| (q, e, s))
        });
        let mut got = [UNSET; N];
        let found = find_n(native, subject, at, &mut got);
        let ok = match (found, want) {
            (Found::Hit { start, end }, Some((q, e, s))) => {
                start == q && end == e && got[..n] == s[..n]
            }
            (Found::Miss, None) => true,
            (Found::Resume(q), w) => {
                resumed += 1;
                at < q
                    && q <= subject.len()
                    && w.is_none_or(|w| w.0 >= q)
                    && got.iter().all(|&g| g == UNSET)
            }
            _ => false,
        };
        if !ok {
            return Err(format!(
                "at {at} of {:?}: native {found:?} {:?}, tries {want:?}",
                String::from_utf8_lossy(subject),
                &got[..n]
            ));
        }
    }
    Ok(Some((subject.len() + 1, resumed)))
}

/// For the C API's tests: one search of `re`'s unanchored search's native
/// code (JF1) from `at`, made as the search that makes the table's code
/// makes it ([`native_of`]); `None` when there is none.
#[cfg(any(test, feature = "test-util"))]
pub fn native_find_once(
    re: &crate::Regex,
    mapper: &'static dyn Mapper,
    subject: &[u8],
    at: usize,
    out: &mut [usize; SLOTS],
) -> Option<Found> {
    let lin = re.program().linear()?;
    lin.jit(mapper);
    let built = lin.regex()?;
    native_of(lin, built, super::built_table(lin, built, true).flatten()?);
    Some(
        built
            .code
            .native_find
            .get()
            .and_then(|n| n.as_deref())?
            .find(subject, at, out),
    )
}

/// For the C API's tests: one anchored search of `re`'s one-pass table's
/// native code at `at` with [`SLOTS`] slots ([`Native::search`]), made as
/// [`native_of`] makes it; `None` when there is none.
#[cfg(any(test, feature = "test-util"))]
pub fn native_search_once(
    re: &crate::Regex,
    mapper: &'static dyn Mapper,
    subject: &[u8],
    at: usize,
    out: &mut [usize; SLOTS],
) -> Option<Option<usize>> {
    let lin = re.program().linear()?;
    lin.jit(mapper);
    let built = lin.regex()?;
    let native = native_of(lin, built, super::built_table(lin, built, true).flatten()?)?;
    Some(native.search(subject, at, out))
}

/// For the C API's tests: each program `re`'s one-pass table and dense
/// DFA lower to (the table, and the forward table for each start kind,
/// anchored or not, as `op::x64::xemit`'s corpus test takes them), named,
/// with its code and x86-64 bytes ([`encode_with_x64`]) and, where it has
/// a find layout, its find code and x86-64 bytes
/// ([`encode_find_with_x64`]), on any architecture.
#[cfg(any(test, feature = "test-util"))]
pub fn x64_programs(re: &crate::Regex) -> Vec<(String, Encoded, Option<EncodedFind>)> {
    let mut out = Vec::new();
    let Some(lin) = re.program().linear() else {
        return out;
    };
    let mut add = |p: Program, name: String| {
        let find = emit::plan_find(&p).and_then(|x| encode_find_with_x64(p.clone(), x));
        if let Some(e) = encode_with_x64(p) {
            out.push((name, e, find));
        }
    };
    let Some(built) = lin.regex() else {
        return out;
    };
    if let Some(p) = super::built_table(lin, built, true)
        .flatten()
        .and_then(lower)
    {
        add(p, "one-pass".into());
    }
    if let Some(d) = lin
        .hir_again()
        .and_then(|hir| dense::build(&hir, lin.facts.newline, lin.facts.synthetic))
    {
        for k in 0..12 {
            if let Some(p) = lower_dense(&d.fwd, k, d.newline) {
                add(p, format!("dense {k}"));
            }
        }
    }
    out
}

/// For the C API's tests: at each start of `subject`, `native`'s search
/// (`code` mapped) against `code`'s program's ([`interpret`]): the end,
/// and on a match every slot of the program's width. `Ok` with the starts
/// searched; `Err` names the first start where they differ.
#[cfg(any(test, feature = "test-util"))]
pub fn check_x64(code: &Encoded, native: &dyn Native, subject: &[u8]) -> Result<usize, String> {
    if code.prog.width() == SLOTS {
        check_x64_at::<SLOTS>(&code.prog, native, subject)
    } else {
        check_x64_at::<WIDE>(&code.prog, native, subject)
    }
}

/// [`check_x64`] with slot arrays of the program's width `N`.
#[cfg(any(test, feature = "test-util"))]
fn check_x64_at<const N: usize>(
    p: &Program,
    native: &dyn Native,
    subject: &[u8],
) -> Result<usize, String> {
    for at in 0..=subject.len() {
        let mut want = [UNSET; N];
        let mut got = [UNSET; N];
        let e_want = interpret(p, subject, at, &mut want);
        let e_got = search_n(native, subject, at, &mut got);
        if e_got != e_want || (e_want.is_some() && got != want) {
            return Err(format!(
                "at {at} of {:?}: program {e_want:?} {want:?}, native {e_got:?} {got:?}",
                String::from_utf8_lossy(subject)
            ));
        }
    }
    Ok(subject.len() + 1)
}

/// For the C API's tests: at each start of `subject`, `native`'s find
/// (`code` mapped) against the leftmost match by tries of `code`'s
/// program ([`interpret`] at each position in turn): the same match and
/// slots, no match, or a resume before which no position matches. `Ok`
/// with the starts searched and the resumes; `Err` names the first start
/// where they differ.
#[cfg(any(test, feature = "test-util"))]
pub fn check_x64_find(
    code: &EncodedFind,
    native: &dyn NativeFind,
    subject: &[u8],
) -> Result<(usize, usize), String> {
    if code.prog.width() == SLOTS {
        check_x64_find_at::<SLOTS>(&code.prog, native, subject)
    } else {
        check_x64_find_at::<WIDE>(&code.prog, native, subject)
    }
}

/// [`check_x64_find`] with slot arrays of the program's width `N`.
#[cfg(any(test, feature = "test-util"))]
fn check_x64_find_at<const N: usize>(
    p: &Program,
    native: &dyn NativeFind,
    subject: &[u8],
) -> Result<(usize, usize), String> {
    // The program's anchored search at each position, once.
    let tries: Vec<Option<(usize, [usize; N])>> = (0..=subject.len())
        .map(|q| {
            let mut s = [UNSET; N];
            interpret(p, subject, q, &mut s).map(|e| (e, s))
        })
        .collect();
    let mut resumed = 0;
    for at in 0..=subject.len() {
        let want = (at..=subject.len()).find_map(|q| tries[q].map(|(e, s)| (q, e, s)));
        let mut got = [UNSET; N];
        let found = find_n(native, subject, at, &mut got);
        let ok = match (found, want) {
            (Found::Hit { start, end }, Some((q, e, s))) => start == q && end == e && got == s,
            (Found::Miss, None) => true,
            (Found::Resume(q), w) => {
                resumed += 1;
                at < q
                    && q <= subject.len()
                    && w.is_none_or(|w| w.0 >= q)
                    && got.iter().all(|&g| g == UNSET)
            }
            _ => false,
        };
        if !ok {
            return Err(format!(
                "at {at} of {:?}: native {found:?} {got:?}, tries {want:?}",
                String::from_utf8_lossy(subject)
            ));
        }
    }
    Ok((subject.len() + 1, resumed))
}

/// For the C API's tests: the ask that decides the one-pass entry
/// (`Linear::ask_entry`).
#[cfg(any(test, feature = "test-util"))]
pub const ENTRY_WINDOW: u32 = super::ENTRY_WINDOW;

verus! {

/// Class `c`'s index after [`scan_ordered`] renames the classes below `n`
/// by `perm`; a class at or past `n` keeps its index.
pub(crate) open spec fn ren(perm: Seq<u8>, n: int, c: u8) -> u8 {
    if (c as int) < n {
        perm[c as int]
    } else {
        c
    }
}

/// `perm` renames the classes below `n` one to one, onto classes below `n`.
pub(crate) open spec fn perm_ok(perm: Seq<u8>, n: int) -> bool {
    &&& perm.len() == 256
    &&& 0 < n <= 256
    &&& forall|c: int| 0 <= c < n ==> (#[trigger] perm[c] as int) < n
    &&& forall|c: int, d: int| 0 <= c < n && 0 <= d < n && #[trigger] perm[c] == #[trigger] perm[d] ==> c == d
}

/// `v` with each class renamed ([`ren`]).
pub(crate) open spec fn renamed(v: Seq<u8>, perm: Seq<u8>, n: int) -> Seq<u8> {
    v.map_values(|c: u8| ren(perm, n, c))
}

/// `q` is block `b` with its classes renamed.
pub(crate) open spec fn block_renamed(b: Block, q: Block, perm: Seq<u8>, n: int) -> bool {
    &&& q.run@ == renamed(b.run@, perm, n)
    &&& q.record == b.record
    &&& q.default == b.default
    &&& q.end == b.end
    &&& q.arms@.len() == b.arms@.len()
    &&& forall|j: int|
        0 <= j < b.arms@.len() ==> (#[trigger] q.arms@[j]).1 == b.arms@[j].1 && q.arms@[j].0@ == renamed(
            b.arms@[j].0@,
            perm,
            n,
        )
}

/// `q` is program `p` with its classes renamed, in the class table and in
/// every block.
pub(crate) open spec fn prog_renamed(p: Program, q: Program, perm: Seq<u8>, n: int) -> bool {
    &&& q.start == p.start
    &&& q.slots == p.slots
    &&& q.newline == p.newline
    &&& q.blocks@.len() == p.blocks@.len()
    &&& forall|u: int| 0 <= u < 256 ==> #[trigger] q.classes@[u] == ren(perm, n, p.classes@[u])
    &&& forall|i: int| 0 <= i < p.blocks@.len() ==> block_renamed(#[trigger] p.blocks@[i], q.blocks@[i], perm, n)
}

proof fn lemma_ren_one_to_one(perm: Seq<u8>, n: int, c: u8, d: u8)
    requires
        perm_ok(perm, n),
        ren(perm, n, c) == ren(perm, n, d),
    ensures
        c == d,
{
    if (c as int) < n && (d as int) < n {
        assert(perm[c as int] == perm[d as int]);
    } else if (c as int) < n {
        assert((perm[c as int] as int) < n);
    } else if (d as int) < n {
        assert((perm[d as int] as int) < n);
    }
}

/// A renamed list holds a renamed class exactly when the list holds the
/// class.
proof fn lemma_renamed_has(v: Seq<u8>, perm: Seq<u8>, n: int, c: u8)
    requires
        perm_ok(perm, n),
    ensures
        renamed(v, perm, n).contains(ren(perm, n, c)) == v.contains(c),
{
    let w = renamed(v, perm, n);
    if v.contains(c) {
        let k = choose|k: int| 0 <= k < v.len() && v[k] == c;
        assert(w[k] == ren(perm, n, c));
    }
    if w.contains(ren(perm, n, c)) {
        let k = choose|k: int| 0 <= k < w.len() && w[k] == ren(perm, n, c);
        lemma_ren_one_to_one(perm, n, v[k], c);
    }
}

proof fn lemma_edge_renamed(b: Block, q: Block, perm: Seq<u8>, n: int, c: u8, i: int)
    requires
        perm_ok(perm, n),
        block_renamed(b, q, perm, n),
    ensures
        spec::edge_from(q, ren(perm, n, c), i) == spec::edge_from(b, c, i),
    decreases b.arms@.len() - i,
{
    if 0 <= i < b.arms@.len() {
        assert(q.arms@[i].0@ == renamed(b.arms@[i].0@, perm, n));
        lemma_renamed_has(b.arms@[i].0@, perm, n, c);
        lemma_edge_renamed(b, q, perm, n, c, i + 1);
    }
}

proof fn lemma_class_renamed(p: Program, q: Program, perm: Seq<u8>, n: int, s: Seq<u8>, pos: int)
    requires
        prog_renamed(p, q, perm, n),
    ensures
        spec::class_at(q, s, pos) == ren(perm, n, spec::class_at(p, s, pos)),
{
    assert(q.classes@[s[pos] as int] == ren(perm, n, p.classes@[s[pos] as int]));
}

proof fn lemma_run_end_renamed(p: Program, q: Program, perm: Seq<u8>, n: int, b: Block, qb: Block, s: Seq<u8>, pos: int)
    requires
        perm_ok(perm, n),
        prog_renamed(p, q, perm, n),
        block_renamed(b, qb, perm, n),
    ensures
        spec::run_end(q, qb, s, pos) == spec::run_end(p, b, s, pos),
    decreases s.len() - pos,
{
    if 0 <= pos < s.len() {
        lemma_class_renamed(p, q, perm, n, s, pos);
        lemma_renamed_has(b.run@, perm, n, spec::class_at(p, s, pos));
        lemma_run_end_renamed(p, q, perm, n, b, qb, s, pos + 1);
    }
}

proof fn lemma_turn_renamed(p: Program, q: Program, perm: Seq<u8>, n: int, s: Seq<u8>, st: spec::IrState)
    requires
        perm_ok(perm, n),
        prog_renamed(p, q, perm, n),
        0 <= st.b < p.blocks@.len(),
    ensures
        spec::ir_turn(q, s, st) == spec::ir_turn(p, s, st),
{
    let b = p.blocks@[st.b];
    let qb = q.blocks@[st.b];
    assert(block_renamed(b, qb, perm, n));
    lemma_run_end_renamed(p, q, perm, n, b, qb, s, st.pos);
    let pos = spec::run_end(p, b, s, st.pos);
    lemma_class_renamed(p, q, perm, n, s, pos);
    lemma_edge_renamed(b, qb, perm, n, spec::class_at(p, s, pos), 0);
}

proof fn lemma_run_renamed(p: Program, q: Program, perm: Seq<u8>, n: int, s: Seq<u8>, st: spec::IrState, fuel: nat)
    requires
        perm_ok(perm, n),
        prog_renamed(p, q, perm, n),
        p.wf(),
        0 <= st.b < p.blocks@.len(),
    ensures
        spec::ir_run(q, s, st, fuel) == spec::ir_run(p, s, st, fuel),
    decreases fuel,
{
    if fuel > 0 {
        lemma_turn_renamed(p, q, perm, n, s, st);
        let blk = p.blocks@[st.b];
        assert(block_wf(blk, p.blocks@.len() as int));
        spec::lemma_edge_wf(blk, spec::class_at(p, s, spec::run_end(p, blk, s, st.pos)), 0, p.blocks@.len() as int);
        if let Ok(next) = spec::ir_turn(p, s, st) {
            lemma_run_renamed(p, q, perm, n, s, next, (fuel - 1) as nat);
        }
    }
}

/// `v` with each class renamed.
fn rename(v: &Vec<u8>, perm: &[u8; 256], n: usize) -> (r: Vec<u8>)
    ensures
        r@ == renamed(v@, perm@, n as int),
{
    let mut r: Vec<u8> = Vec::with_capacity(v.len());
    let mut i: usize = 0;
    while i < v.len()
        invariant
            i <= v@.len(),
            r@ == renamed(v@.subrange(0, i as int), perm@, n as int),
        decreases v@.len() - i,
    {
        let c = v[i];
        let d = if (c as usize) < n {
            perm[c as usize]
        } else {
            c
        };
        proof {
            assert(v@.subrange(0, i + 1) == v@.subrange(0, i as int).push(c));
        }
        r.push(d);
        i += 1;
    }
    proof {
        assert(v@.subrange(0, v@.len() as int) == v@);
    }
    r
}

/// `perm` renames the classes below `n` one to one onto them, checked.
fn perm_check(perm: &[u8; 256], n: usize) -> (r: bool)
    requires
        0 < n <= 256,
    ensures
        r ==> perm_ok(perm@, n as int),
{
    let mut seen = [false; 256];
    let mut c: usize = 0;
    while c < n
        invariant
            0 < n <= 256,
            c <= n,
            forall|d: int| 0 <= d < c ==> (#[trigger] perm@[d] as int) < n && seen@[perm@[d] as int],
            forall|x: int| 0 <= x < 256 && #[trigger] seen@[x] ==> exists|d: int| 0 <= d < c && perm@[d] as int == x,
            forall|d: int, e: int| 0 <= d < c && 0 <= e < c && #[trigger] perm@[d] == #[trigger] perm@[e] ==> d == e,
        decreases n - c,
    {
        let x = perm[c] as usize;
        if x >= n || seen[x] {
            return false;
        }
        let ghost before = seen@;
        seen[x] = true;
        proof {
            assert forall|y: int| 0 <= y < 256 && #[trigger] seen@[y] implies exists|d: int| 0 <= d < c + 1 && perm@[d] as int == y by {
                if y != x as int {
                    assert(before[y]);
                } else {
                    assert(perm@[c as int] as int == y);
                }
            }
            assert forall|d: int, e: int| 0 <= d < c + 1 && 0 <= e < c + 1 && #[trigger] perm@[d] == #[trigger] perm@[e] implies d == e by {
                if d < c && e == c {
                    assert(before[perm@[d] as int]);
                } else if e < c && d == c {
                    assert(before[perm@[e] as int]);
                }
            }
        }
        c += 1;
    }
    true
}

/// Of the find program as lowered (`p`) and its [`scan_ordered`] renaming
/// (`q`), the one whose find code is smaller, as its code; `q` on a tie. The
/// sizes come from the layouts (`emit::plan_find`), so only the one chosen
/// is emitted.
/// The renaming makes the start scan's dispatch one compare, but it can
/// split another block's consecutive classes and grow that block's
/// dispatch (4 of 197 corpus and consumer programs, by 12 to 18 words).
pub(crate) fn smaller_find(p: Program, q: Program) -> (r: Option<EncodedFind>)
    requires
        p.wf(),
        q.wf(),
    ensures
        r matches Some(e) ==> e.prog_view() == p || e.prog_view() == q,
{
    let xp = emit::plan_find(&p);
    let xq = emit::plan_find(&q);
    match xq {
        Some(b) => match xp {
            Some(a) => {
                if b.words(Ghost(q)) <= a.words(Ghost(p)) {
                    encode_find(q, b)
                } else {
                    encode_find(p, a)
                }
            },
            None => encode_find(q, b),
        },
        None => match xp {
            Some(a) => encode_find(p, a),
            None => None,
        },
    }
}

/// `p` with its classes renamed so the classes the find program's start
/// scan stays on ([`find_of`]'s `scan` run) come after every other class:
/// the scan's dispatch on the class is then one compare (`dispatch`
/// merges consecutive classes with one target), where the classes in unit
/// order alternate between staying and stopping (tokenize's
/// `(\s+|[{}()\[\];,=>.$-])`, whose exit set is too many ranges for a
/// vector run). Only the class indices change, the same way in the class
/// table and in every block, so the program searches as `p` from every
/// position. `None`, for `p` as it is, when the scan has no run (or the
/// renaming fails [`perm_check`]).
pub(crate) fn scan_ordered(p: &Program) -> (r: Option<Program>)
    requires
        p.wf(),
    ensures
        r matches Some(q) ==> q.wf(),
        r matches Some(q) ==> forall|s: Seq<u8>, at: int, out: Seq<usize>|
            #[trigger] spec::ir_search(q, s, at, out) == spec::ir_search(*p, s, at, out),
{
    let mut n: usize = 1;
    let mut u: usize = 0;
    while u < 256
        invariant
            u <= 256,
            1 <= n <= 256,
            forall|v: int| 0 <= v < u ==> (#[trigger] p.classes@[v] as int) < n,
        decreases 256 - u,
    {
        if p.classes[u] as usize >= n {
            n = p.classes[u] as usize + 1;
        }
        u += 1;
    }
    let f = find_of(p);
    if f.line || f.scan.run.len() == 0 {
        return None;
    }
    // The classes the scan stops on first, then the ones it stays on.
    let mut perm = [0u8; 256];
    let mut next: usize = 0;
    let mut pass: usize = 0;
    while pass < 2
        invariant
            pass <= 2,
            1 <= n <= 256,
            next <= pass * 256,
        decreases 2 - pass,
    {
        let mut c: usize = 0;
        while c < n
            invariant
                c <= n <= 256,
                next <= pass * 256 + c,
                pass < 2,
            decreases n - c,
        {
            if has(&f.scan.run, c as u8) == (pass == 1) {
                perm[c] = (next % 256) as u8;
                next += 1;
            }
            c += 1;
        }
        pass += 1;
    }
    if !perm_check(&perm, n) {
        return None;
    }
    let mut classes = p.classes;
    let mut v: usize = 0;
    while v < 256
        invariant
            v <= 256,
            perm_ok(perm@, n as int),
            forall|w: int| 0 <= w < 256 ==> (#[trigger] p.classes@[w] as int) < n,
            forall|w: int| 0 <= w < v ==> #[trigger] classes@[w] == ren(perm@, n as int, p.classes@[w]),
        decreases 256 - v,
    {
        classes[v] = perm[p.classes[v] as usize];
        v += 1;
    }
    let mut blocks: Vec<Block> = Vec::new();
    let mut i: usize = 0;
    while i < p.blocks.len()
        invariant
            i <= p.blocks@.len(),
            p.wf(),
            blocks@.len() == i,
            forall|j: int| 0 <= j < i ==> block_renamed(#[trigger] p.blocks@[j], blocks@[j], perm@, n as int),
            forall|j: int| 0 <= j < i ==> block_wf(#[trigger] blocks@[j], p.blocks@.len() as int),
        decreases p.blocks@.len() - i,
    {
        let b = &p.blocks[i];
        let mut arms: Vec<(Vec<u8>, Edge)> = Vec::with_capacity(b.arms.len());
        let mut j: usize = 0;
        while j < b.arms.len()
            invariant
                j <= b.arms@.len(),
                arms@.len() == j,
                forall|k: int|
                    0 <= k < j ==> (#[trigger] arms@[k]).1 == b.arms@[k].1 && arms@[k].0@ == renamed(
                        b.arms@[k].0@,
                        perm@,
                        n as int,
                    ),
            decreases b.arms@.len() - j,
        {
            arms.push((rename(&b.arms[j].0, &perm, n), b.arms[j].1));
            j += 1;
        }
        let q = Block { run: rename(&b.run, &perm, n), record: b.record, arms, default: b.default, end: b.end };
        proof {
            assert(block_wf(p.blocks@[i as int], p.blocks@.len() as int));
            assert(block_wf(q, p.blocks@.len() as int)) by {
                assert forall|k: int| 0 <= k < q.arms@.len() implies edge_wf(#[trigger] q.arms@[k].1, p.blocks@.len() as int) by {
                    assert(q.arms@[k].1 == b.arms@[k].1);
                }
            }
        }
        blocks.push(q);
        i += 1;
    }
    let r = Program { classes, blocks, start: p.start, slots: p.slots, newline: p.newline };
    proof {
        assert(prog_renamed(*p, r, perm@, n as int));
        assert forall|s: Seq<u8>, at: int, out: Seq<usize>| #[trigger] spec::ir_search(r, s, at, out) == spec::ir_search(*p, s, at, out) by {
            lemma_run_renamed(*p, r, perm@, n as int, s, spec::ir_start(*p, at, out), (s.len() - at + 1) as nat);
            assert(spec::ir_start(r, at, out) == spec::ir_start(*p, at, out));
        }
    }
    Some(r)
}

} // verus!

#[cfg(test)]
mod scan_ordered_tests {
    use super::*;
    use crate::options::{CompileOptions, MULTILINE};
    use crate::regex::Regex;

    // The renumbered program answers as the program from every start, and
    // its start scan's stay classes come last.
    #[test]
    fn scan_ordered_answers_as_the_program() {
        let cases: &[(&str, u32, &[&[u8]])] = &[
            (
                r"(\s+|[{}()\[\];,=>.$-])",
                0,
                &[
                    b"f($a, $b) {\n x = 1;",
                    b"abc",
                    b"<?php\nfunction a($x) { return [1,2]; }",
                ],
            ),
            (
                r"\{\{\s*(\w+)(?:\|(\w+))?\s*\}\}",
                0,
                &[b"a {{ x }} {{y|z}} {{ z", b"{{{{a}}"],
            ),
            (
                r"EXPORT_SYMBOL(_GPL)?\(\w+\)",
                0,
                &[
                    b"\tEINVAL; EXPORT_SYMBOL_GPL(f);",
                    b"E E E EXPORT_SYMBOL(x)",
                ],
            ),
            (r"`([^`]+)`", 0, &[b"a `b` c ``", b"`"]),
            (
                r#"^(\S+) \S+ \S+ \[([^\]]+)\] "(\S+) (\S+) [^"]*" (\d{3}) (\d+)"#,
                MULTILINE,
                &[b"x \"-\"\n1.2 - - [d] \"GET /a H\" 200 5 z\n"],
            ),
        ];
        let mut renumbered = 0;
        for &(pat, opts, subjects) in cases {
            let re =
                Regex::new_tiered_up(pat.as_bytes(), &CompileOptions::with_options(opts)).unwrap();
            let lin = re.program().linear().unwrap();
            let p = lower(lin.onepass_table().unwrap()).unwrap();
            let q = scan_ordered(&p).unwrap_or_else(|| p.clone());
            if q != p {
                renumbered += 1;
                let words = |x: &Program| {
                    a64::encode_find(x, &find_of(x), FIND_TRIES).map(|(w, _)| w.len())
                };
                if pat.starts_with(r"(\s+") {
                    // tokenize's scan: a compare tree over 23 classes, then one compare.
                    assert!(
                        words(&q) < words(&p),
                        "{pat}: {:?} -> {:?}",
                        words(&p),
                        words(&q)
                    );
                }
                let f = find_of(&q);
                let n = q.classes.iter().map(|&c| usize::from(c) + 1).max().unwrap();
                let first = (0..n).find(|&c| f.scan.run.contains(&(c as u8))).unwrap();
                assert!(
                    (first..n).all(|c| f.scan.run.contains(&(c as u8))),
                    "{pat}: stay classes not last"
                );
            }
            for s in subjects {
                for at in 0..=s.len() {
                    let (mut o1, mut o2) = ([UNSET; SLOTS], [UNSET; SLOTS]);
                    let r1 = interpret(&p, s, at, &mut o1);
                    let r2 = interpret(&q, s, at, &mut o2);
                    assert_eq!((r1, o1), (r2, o2), "{pat} at {at}");
                }
            }
        }
        assert!(renumbered >= 3, "renumbered {renumbered}");
    }

    // The find code is the smaller of the lowered program's and its
    // renaming's: the renaming for tokenize, whose scan it shortens, and the
    // lowered program where the renaming would grow another block's
    // dispatch.
    #[test]
    fn the_find_code_is_the_smaller_of_the_two() {
        if !cfg!(target_arch = "aarch64") {
            return;
        }
        for (pat, renamed) in [
            (r"(\s+|[{}()\[\];,=>.$-])", true),
            (r"EXPORT_SYMBOL(_GPL)?\(\w+\)", false),
            (
                r"^(https?)://([a-zA-Z0-9.-]+)(?::(\d+))?(/[^\s?#]*)?(?:\?([^\s#]*))?$",
                false,
            ),
        ] {
            let re =
                Regex::new_tiered_up(pat.as_bytes(), &CompileOptions::with_options(0)).unwrap();
            let lin = re.program().linear().unwrap();
            let p = lower(lin.onepass_table().unwrap()).unwrap();
            let q = scan_ordered(&p).unwrap_or_else(|| p.clone());
            let a = encode_find(p.clone(), emit::plan_find(&p).unwrap())
                .unwrap()
                .bytes()
                .len();
            let b = encode_find(q.clone(), emit::plan_find(&q).unwrap())
                .unwrap()
                .bytes()
                .len();
            assert_eq!(b < a, renamed, "{pat}: {a} -> {b} bytes");
            let code = smaller_find(p.clone(), q.clone()).unwrap();
            let want = if renamed { &q } else { &p };
            assert_eq!(code.prog(), want, "{pat}: program");
            assert_eq!(code.bytes().len(), a.min(b), "{pat}: code");
        }
    }
}
