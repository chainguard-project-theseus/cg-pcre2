//! Script runs (`(*script_run:...)`, `(*sr:...)`, #107; design 4.6).
//!
//! The compiler saves the group's start in a register
//! ([`Inst::RegSavePos`]) and ends the group with [`Inst::ScriptRun`],
//! which checks the characters between the two positions the way
//! upstream's `PRIV(script_run)` does and backtracks into the body when
//! they are not a script run:
//!
//! - fewer than two characters always pass;
//! - a character of script Unknown fails the run;
//! - Common and Inherited characters without Script_Extensions go with
//!   any script;
//! - the other characters must share a script, counting each one's
//!   Script_Extensions, with upstream's Han rules: Han goes with Hiragana
//!   and Katakana, with Bopomofo, or with Hangul;
//! - all decimal digits (Nd) must come from one set of ten.
//!
//! Outside UTF mode each code unit is the character of its value (Latin-1
//! for 8-bit units; above 255 too in the 16- and 32-bit libraries, and a
//! value above U+10FFFF has script Unknown), as upstream checks it. In UTF
//! mode characters are decoded at the unit's width; an invalid sequence
//! (only possible with `PCRE2_NO_UTF_CHECK`) counts as one unit of script
//! Unknown, so a run containing one fails, unless upstream reads it as a
//! character (`unicode::decode`: a surrogate, whose script is Unknown
//! too).
//!
//! The check is a left-to-right fold over the characters ([`Run::push`]),
//! and its verdict is prefix-closed: a run that passes to some end passes
//! to every earlier one, and a run that fails at a character fails at
//! every later end. An attempt keeps what it learned in the match state's
//! script-run table, one entry per start ([`SrEntry`], `Runs::table`,
//! verus/theorems/SC1.md): the furthest end known to pass with the fold's
//! state there, and an end known to fail. A check that backtracking
//! shrinks is answered from it without reading, and one that grows reads
//! only past the furthest end known to pass. Each character read is
//! charged one match call (ABI-004), so the work of every check stays
//! inside `match_limit`, and each character after a start is read once
//! per attempt rather than once per backtrack.
//!
//! The table is a cache: a start takes the slot of its distance past the
//! attempt's start (modulo the table's length where the table does not
//! reach it), and an entry names its start, so only an entry for the
//! check's own start is read. It grows within max(16, 4 × (F + 1))
//! entries, F the starts the attempt recorded, so its size follows the
//! starts the attempt checked, each a match call, not how far apart they
//! are or the subject. It is charged to the
//! heap limit as the class runs are: it grows only into the heap slack
//! the attempt has, and the heap check drops it with them, freeing it,
//! before it would trip the limit. Where it does not fit, could not be
//! allocated or was dropped, each check reads its run from the start as
//! it did before the table, so the table never makes a match fail.

// Verus does not support `while let` or let chains, so the verified code
// here writes them as `loop` with `let`-`else` and as nested `if`s.
#![allow(clippy::while_let_loop, clippy::collapsible_if)]

use cg_pcre2_syntax::codes;
use cg_pcre2_unicode::props::{self as uprops, GeneralCategory, Script};

use super::exec::{CodeUnit, Machine, Step, prefix};
use super::prog::Inst;
use super::runs::Runs;
#[cfg(verus_keep_ghost)]
use super::spec::char_at_spec;
use super::unicode;
use vstd::prelude::*;

verus! {


const INTERNAL: i32 = codes::ERROR_INTERNAL;

/// Upstream's `ucd_digit_sets` (PCRE2 10.49, Unicode 17.0.0): the code
/// point of the '9' of every set of ten decimal digits, ascending. A digit
/// belongs to the first set whose '9' is not below it. The test
/// `digit_sets_match_tables` checks the list against the property tables.
const DIGIT_NINES: [u32; 77] = [
    0x00039, 0x00669, 0x006f9, 0x007c9, 0x0096f, 0x009ef, 0x00a6f, 0x00aef, 0x00b6f, 0x00bef,
    0x00c6f, 0x00cef, 0x00d6f, 0x00def, 0x00e59, 0x00ed9, 0x00f29, 0x01049, 0x01099, 0x017e9,
    0x01819, 0x0194f, 0x019d9, 0x01a89, 0x01a99, 0x01b59, 0x01bb9, 0x01c49, 0x01c59, 0x0a629,
    0x0a8d9, 0x0a909, 0x0a9d9, 0x0a9f9, 0x0aa59, 0x0abf9, 0x0ff19, 0x104a9, 0x10d39, 0x10d49,
    0x1106f, 0x110f9, 0x1113f, 0x111d9, 0x112f9, 0x11459, 0x114d9, 0x11659, 0x116c9, 0x116d9,
    0x116e3, 0x11739, 0x118e9, 0x11959, 0x11bf9, 0x11c59, 0x11d59, 0x11da9, 0x11de9, 0x11f59,
    0x16139, 0x16a69, 0x16ac9, 0x16b59, 0x16d79, 0x1ccf9, 0x1d7d7, 0x1d7e1, 0x1d7eb, 0x1d7f5,
    0x1d7ff, 0x1e149, 0x1e2f9, 0x1e4f9, 0x1e5fa, 0x1e959, 0x1fbf9,
];

/// Words in a map over every `Script` value.
const MAP_WORDS: usize = 6;

/// A set of scripts: bit `s % 32` of word `s / 32`.
type Map = [u32; MAP_WORDS];

/// What an attempt learned of the checks from one start (SC1), an entry of
/// the match state's script-run table (`Runs::table`, at index `start`
/// less the attempt's start):
/// the check passes to `pass` with the fold's state `run` there, and fails
/// to `fail`. `pass` is `start` or a boundary, and `fail` a boundary
/// ([`bnd`]). What a check from a start passes or fails at is the same
/// whichever group checks it, so the entry belongs to the start alone. A
/// blank entry's start is `usize::MAX`, which no position is.
#[derive(Clone, Copy, Debug)]
pub(crate) struct SrEntry {
    start: usize,
    pass: usize,
    run: Run,
    fail: Option<usize>,
}

impl SrEntry {
    /// The entry no check recorded.
    pub(crate) fn blank() -> SrEntry {
        SrEntry { start: usize::MAX, pass: usize::MAX, run: Run::init(), fail: None }
    }

    /// The start this entry is of.
    pub(crate) fn start(&self) -> usize {
        self.start
    }

    /// The entry for a start nothing is known of yet but that the empty
    /// run passes.
    fn fresh(start: usize) -> (r: SrEntry)
        ensures
            r.start == start && r.pass == start && rv(r.run) == run_init() && r.fail is None,
    {
        SrEntry { start, pass: start, run: Run::init(), fail: None }
    }
}

/// The table's property of an entry: it holds of `w` in UTF mode `utf`
/// (`vm::exec::runs_hold` states it of every entry the attempt reads).
pub(crate) open spec fn entry_prop<U: CodeUnit>(w: Seq<U>, utf: bool) -> spec_fn(SrEntry) -> bool {
    |e: SrEntry| entry_ok(e, w, utf)
}

/// One entry holds of `w`.
pub(crate) closed spec fn entry_ok<U: CodeUnit>(e: SrEntry, w: Seq<U>, utf: bool) -> bool {
    e.start != usize::MAX ==> {
        &&& e.start <= e.pass <= w.len()
        &&& (e.pass == e.start || bnd(w, utf, e.pass as int))
        &&& walk(w.subrange(0, e.pass as int), utf, e.start as int, e.pass as int, run_init()) == Some(
            (rv(e.run), e.pass as int),
        )
        &&& e.fail matches Some(f) ==> {
            &&& e.start < f <= w.len()
            &&& bnd(w, utf, f as int)
            &&& walk(w.subrange(0, f as int), utf, e.start as int, f as int, run_init()) is None
        }
    }
}

/// `q` is a boundary of `w`: no character the check reads, in any window
/// of `w` that ends after `q`, starts before `q` and ends after it. Outside
/// UTF mode every position is one; in UTF mode, one at the end or at a
/// unit that continues no character.
spec fn bnd<U: CodeUnit>(w: Seq<U>, utf: bool, q: int) -> bool {
    !utf || q >= w.len() || !w[q].spec_continuation()
}

/// [`bnd`], read from the subject.
fn boundary<U: CodeUnit>(whole: &[U], utf: bool, q: usize) -> (r: bool)
    ensures
        r == bnd(whole@, utf, q as int),
{
    if !utf || q >= whole.len() {
        return true;
    }
    !whole[q].is_continuation()
}

/// The script run from `start` to `end` passes over the subject `w`
/// (SC1): the fold over the characters the check reads in `w` cut at
/// `end` accepts every one of them.
pub(crate) closed spec fn sr_pass<U: CodeUnit>(w: Seq<U>, utf: bool, start: int, end: int) -> bool {
    walk(w.subrange(0, end), utf, start, end, run_init()) is Some
}

/// What the check reads at `p` of the window `w`: the character there and
/// its length, as [`Chars::next_char`] decodes it (an invalid sequence is
/// one unit above U+10FFFF).
spec fn sr_read<U: CodeUnit>(w: Seq<U>, utf: bool, p: int) -> (u32, int) {
    match char_at_spec(w, utf, p) {
        Some((c, n)) => (c, n),
        None => (u32::MAX, 1),
    }
}

/// The fold from `p` with state `v` over the window `w`, up to the first
/// position at or past `t`: that position and the state there, or `None`
/// when a character fails the run.
spec fn walk<U: CodeUnit>(w: Seq<U>, utf: bool, p: int, t: int, v: RunV) -> Option<(RunV, int)>
    decreases (if p < t {
        t - p
    } else {
        0
    }),
{
    if p >= t {
        Some((v, p))
    } else {
        let r = sr_read(w, utf, p);
        if r.1 < 1 {
            None
        } else {
            let s = spec_push(v, r.0);
            if s.1 {
                walk(w, utf, p + r.1, t, s.0)
            } else {
                None
            }
        }
    }
}

/// A read inside the window ends inside it, one to four units on.
proof fn lemma_read_bounds<U: CodeUnit>(w: Seq<U>, utf: bool, p: int)
    requires
        0 <= p < w.len(),
    ensures
        1 <= sr_read(w, utf, p).1 <= 4,
        p + sr_read(w, utf, p).1 <= w.len(),
{
    reveal(char_at_spec);
    if utf && !w[p].spec_single() {
        if U::spec_char_at(w, p) {
            U::lemma_char_shape(w, p);
        } else {
            U::lemma_unchecked_bounds(w, p);
        }
    }
}

/// A read is local (SC1): in a window cut at `f`, a read that ended by
/// `f` in the window cut at `t` reads the same.
proof fn lemma_read_cut<U: CodeUnit>(w: Seq<U>, utf: bool, f: int, t: int, p: int)
    requires
        0 <= p < f <= t <= w.len(),
        p + sr_read(w.subrange(0, t), utf, p).1 <= f,
    ensures
        sr_read(w.subrange(0, f), utf, p) == sr_read(w.subrange(0, t), utf, p),
{
    reveal(char_at_spec);
    let wt = w.subrange(0, t);
    let wf = w.subrange(0, f);
    assert(wf =~= wt.subrange(0, f));
    assert(wf[p] == wt[p]);
    if utf && !wt[p].spec_single() {
        if U::spec_char_at(wt, p) {
            U::lemma_char_shape(wt, p);
            U::lemma_char_some(wt, p);
            let st = U::spec_step(wt, p);
            assert(wf.subrange(p, p + (st - p)) =~= wt.subrange(p, st));
            U::lemma_char_local(wt, p, wf, p);
        } else {
            if U::spec_char_at(wf, p) {
                U::lemma_char_shape(wf, p);
                let st = U::spec_step(wf, p);
                assert(wt.subrange(p, p + (st - p)) =~= wf.subrange(p, st));
                U::lemma_char_local(wf, p, wt, p);
            }
            U::lemma_unchecked_read(wt, f, p);
        }
    }
}

/// A read before a boundary is stable (SC1): the window cut at the
/// boundary `b` and any window cut later read the same there.
proof fn lemma_read_stable<U: CodeUnit>(w: Seq<U>, utf: bool, b: int, t: int, p: int)
    requires
        0 <= p < b <= t <= w.len(),
        bnd(w, utf, b),
    ensures
        sr_read(w.subrange(0, b), utf, p) == sr_read(w.subrange(0, t), utf, p),
{
    let wt = w.subrange(0, t);
    lemma_read_bounds(wt, utf, p);
    let n = sr_read(wt, utf, p).1;
    if p + n <= b {
        lemma_read_cut(w, utf, b, t, p);
    } else {
        // `b` is inside the character read at `p`, so it continues it,
        // which a boundary does not.
        reveal(char_at_spec);
        assert(wt[b] == w[b]);
        if U::spec_char_at(wt, p) {
            U::lemma_char_shape(wt, p);
            U::lemma_char_some(wt, p);
            assert(wt[b].spec_continuation());
        } else {
            U::lemma_unchecked_read(wt, t, p);
            assert(wt[b].spec_continuation());
        }
    }
}

/// The fold to a position is the fold to an earlier position it lands on,
/// then on from there.
proof fn lemma_walk_split<U: CodeUnit>(w: Seq<U>, utf: bool, a: int, p: int, t: int, y: RunV, x: RunV)
    requires
        a <= p <= t,
        walk(w, utf, a, p, y) == Some((x, p)),
    ensures
        walk(w, utf, a, t, y) == walk(w, utf, p, t, x),
    decreases p - a,
{
    if a < p {
        let (c, n) = sr_read(w, utf, a);
        let (y2, _) = spec_push(y, c);
        if a + n > p {
            assert(walk(w, utf, a + n, p, y2) == Some((y2, a + n)));
        }
        lemma_walk_split(w, utf, a + n, p, t, y2, x);
    }
}

/// One more character the fold accepts moves where it lands.
proof fn lemma_walk_step<U: CodeUnit>(w: Seq<U>, utf: bool, a: int, p: int, y: RunV, x: RunV, x2: RunV)
    requires
        0 <= a <= p < w.len(),
        walk(w, utf, a, p, y) == Some((x, p)),
        spec_push(x, sr_read(w, utf, p).0) == (x2, true),
    ensures
        walk(w, utf, a, p + sr_read(w, utf, p).1, y) == Some((x2, p + sr_read(w, utf, p).1)),
    decreases p - a,
{
    lemma_read_bounds(w, utf, p);
    let n = sr_read(w, utf, p).1;
    assert(walk(w, utf, p + n, p + n, x2) == Some((x2, p + n)));
    if a < p {
        let (c1, n1) = sr_read(w, utf, a);
        let (y1, _) = spec_push(y, c1);
        if a + n1 > p {
            assert(walk(w, utf, a + n1, p, y1) == Some((y1, a + n1)));
        }
        lemma_walk_step(w, utf, a + n1, p, y1, x, x2);
    }
}

/// A fold over the window cut at `e` that lands on `t` reads the same in
/// the window cut at any `f` from `t` to `e` (SC1).
proof fn lemma_walk_cut<U: CodeUnit>(w: Seq<U>, utf: bool, f: int, e: int, a: int, t: int, y: RunV, x: RunV)
    requires
        0 <= a <= t <= f <= e <= w.len(),
        walk(w.subrange(0, e), utf, a, t, y) == Some((x, t)),
    ensures
        walk(w.subrange(0, f), utf, a, t, y) == Some((x, t)),
    decreases t - a,
{
    if a < t {
        let we = w.subrange(0, e);
        let (c, n) = sr_read(we, utf, a);
        let (y2, _) = spec_push(y, c);
        if a + n > t {
            assert(walk(we, utf, a + n, t, y2) == Some((y2, a + n)));
        }
        lemma_read_cut(w, utf, f, e, a);
        lemma_walk_cut(w, utf, f, e, a + n, t, y2, x);
    }
}

/// A fold over the window cut at a boundary `b` that lands on `b` reads
/// the same in the window cut at any later `e` (SC1).
proof fn lemma_walk_extend<U: CodeUnit>(w: Seq<U>, utf: bool, b: int, e: int, a: int, y: RunV, x: RunV)
    requires
        0 <= a <= b <= e <= w.len(),
        bnd(w, utf, b),
        walk(w.subrange(0, b), utf, a, b, y) == Some((x, b)),
    ensures
        walk(w.subrange(0, e), utf, a, b, y) == Some((x, b)),
    decreases b - a,
{
    if a < b {
        let wb = w.subrange(0, b);
        let (c, n) = sr_read(wb, utf, a);
        let (y2, _) = spec_push(y, c);
        if a + n > b {
            assert(walk(wb, utf, a + n, b, y2) == Some((y2, a + n)));
        }
        lemma_read_stable(w, utf, b, e, a);
        lemma_walk_extend(w, utf, b, e, a + n, y2, x);
    }
}

/// Prefix closure (SC1): a run that passes to `q` passes to every
/// boundary `e` before it.
proof fn lemma_walk_shrink<U: CodeUnit>(w: Seq<U>, utf: bool, e: int, q: int, a: int, y: RunV, x: RunV)
    requires
        0 <= a <= e <= q <= w.len(),
        bnd(w, utf, e),
        walk(w.subrange(0, q), utf, a, q, y) == Some((x, q)),
    ensures
        walk(w.subrange(0, e), utf, a, e, y) is Some,
    decreases e - a,
{
    if a < e {
        let wq = w.subrange(0, q);
        let we = w.subrange(0, e);
        let (c, n) = sr_read(wq, utf, a);
        let (y2, _) = spec_push(y, c);
        lemma_read_stable(w, utf, e, q, a);
        lemma_read_bounds(we, utf, a);
        lemma_walk_shrink(w, utf, e, q, a + n, y2, x);
    }
}

/// Prefix closure, for failure (SC1): a run that fails to a boundary `r`
/// fails to every later end.
proof fn lemma_walk_fail<U: CodeUnit>(w: Seq<U>, utf: bool, r: int, e: int, a: int, y: RunV)
    requires
        0 <= a <= r <= e <= w.len(),
        bnd(w, utf, r),
        walk(w.subrange(0, r), utf, a, r, y) is None,
    ensures
        walk(w.subrange(0, e), utf, a, e, y) is None,
    decreases r - a,
{
    let wr = w.subrange(0, r);
    let (c, n) = sr_read(wr, utf, a);
    let (y2, ok) = spec_push(y, c);
    lemma_read_stable(w, utf, r, e, a);
    lemma_read_bounds(wr, utf, a);
    if ok {
        lemma_walk_fail(w, utf, r, e, a + n, y2);
    }
}

/// The check reads nothing past its end (VS-sr, #1600): over a window of
/// `w` that reaches `end` it answers as over `w`, so the state model's
/// check over the attempt's window (`spec::sr_next`) is the VM's over the
/// whole subject.
pub(crate) proof fn lemma_sr_pass_window<U: CodeUnit>(w: Seq<U>, k: int, utf: bool, start: int, end: int)
    requires
        0 <= end <= k <= w.len(),
    ensures
        sr_pass(w.subrange(0, k), utf, start, end) == sr_pass(w, utf, start, end),
{
    assert(w.subrange(0, k).subrange(0, end) =~= w.subrange(0, end));
}

/// A run of one unit passes (VS-sr, #1600): fewer than two characters
/// always do, in either mode.
pub(crate) proof fn lemma_sr_pass_one<U: CodeUnit>(w: Seq<U>, utf: bool, start: int)
    requires
        0 <= start < w.len(),
    ensures
        sr_pass(w, utf, start, start + 1),
{
    let we = w.subrange(0, start + 1);
    lemma_read_bounds(we, utf, start);
    let (c, n) = sr_read(we, utf, start);
    assert(n == 1);
    assert(spec_push(run_init(), c).1);
    assert(walk(we, utf, start + 1, start + 1, spec_push(run_init(), c).0) is Some);
}

/// The script and digit part of a run's state over Latin-1 characters
/// (SC1-L1, #1600): no script required yet, or a map that has Latin
/// (script 0, bit 0 of the first word); no digit yet, or the ASCII
/// digits' set (`DIGIT_NINES[0]`). A Han state never arises: no Latin-1
/// character is Han, Hiragana, Katakana, Bopomofo or Hangul.
spec fn l1_core(v: RunV) -> bool {
    &&& v.2 is Unset || (v.2 is Map && v.3.len() == 6 && (v.3[0] & 1u32) == 1u32)
    &&& v.4 is None || v.4 == Some(DIGIT_NINES@[0])
}

/// [`l1_core`], and a first character held back (the count at one) is
/// Latin-1 too: the state of a run of 8-bit units outside UTF mode.
spec fn l1_state(v: RunV) -> bool {
    &&& l1_core(v)
    &&& v.0 == 1 ==> (v.1 matches Some(f) && f < 0x100)
}

/// A map word with Latin's bit keeps it under `&` with another that has
/// it, so the six words' intersection is not empty.
proof fn lemma_l1_bits(r0: u32, r1: u32, r2: u32, r3: u32, r4: u32, r5: u32, m0: u32, m1: u32, m2: u32, m3: u32, m4: u32, m5: u32)
    requires
        (r0 & 1u32) == 1u32,
        (m0 & 1u32) == 1u32,
    ensures
        ((r0 & m0) & 1u32) == 1u32,
        ((r0 & m0) | (r1 & m1) | (r2 & m2) | (r3 & m3) | (r4 & m4) | (r5 & m5)) != 0u32,
{
    assert(((r0 & m0) & 1u32) == 1u32) by (bit_vector)
        requires
            (r0 & 1u32) == 1u32,
            (m0 & 1u32) == 1u32,
    ;
    assert(((r0 & m0) | (r1 & m1) | (r2 & m2) | (r3 & m3) | (r4 & m4) | (r5 & m5)) != 0u32) by (bit_vector)
        requires
            ((r0 & m0) & 1u32) == 1u32,
    ;
}

/// One check of a Latin-1 character keeps [`l1_core`] and passes
/// (SC1-L1): its script is Latin, Common or Inherited, any
/// Script_Extensions set it has holds Latin, and a digit is an ASCII one
/// (`uprops::lemma_latin1_props`).
proof fn lemma_l1_check(v: RunV, c: u32)
    requires
        l1_core(v),
        c < 0x100,
    ensures
        spec_check(v, c).1,
        l1_core(spec_check(v, c).0),
        spec_check(v, c).0.0 == v.0,
        spec_check(v, c).0.1 == v.1,
{
    uprops::lemma_latin1_props(c);
    let rec = uprops::spec_props(c);
    let script = rec.script;
    let scx = rec.spec_scx_bits();
    let has_scx = (scx[0] | scx[1] | scx[2] | scx[3]) != 0;
    let common = script == Script::Common || script == Script::Inherited;
    if has_scx || !common {
        let base = seq![scx[0], scx[1], scx[2], scx[3], 0u32, 0u32];
        let map = if !common {
            spec_set(base, script)
        } else {
            base
        };
        if !common {
            assert(script == Script::Latin);
            assert(map == base.update(0, base[0] | (1u32 << 0usize)));
            let b0 = base[0];
            assert(((b0 | (1u32 << 0usize)) & 1u32) == 1u32) by (bit_vector);
        } else {
            assert(has_scx);
            if scx[0] == 0u32 && scx[1] == 0u32 && scx[2] == 0u32 && scx[3] == 0u32 {
                assert((0u32 | 0u32 | 0u32 | 0u32) == 0u32) by (bit_vector);
            }
        }
        assert(map.len() == 6 && (map[0] & 1u32) == 1u32);
        if v.2 is Map {
            let r = v.3;
            lemma_l1_bits(r[0], r[1], r[2], r[3], r[4], r[5], map[0], map[1], map[2], map[3], map[4], map[5]);
        }
    }
    if rec.category == GeneralCategory::Nd {
        assert(0x30 <= c <= 0x39);
        assert(DIGIT_NINES@[0] == 0x39u32);
        assert(first_nine(c, 0) == 0);
    }
}

/// Adding a Latin-1 character to a run in [`l1_state`] passes and keeps
/// it (SC1-L1): the first is held back, the second checks both, and every
/// later one checks itself ([`lemma_l1_check`]).
proof fn lemma_l1_push(v: RunV, c: u32)
    requires
        l1_state(v),
        c < 0x100,
    ensures
        spec_push(v, c).1,
        l1_state(spec_push(v, c).0),
{
    let n: usize = if v.0 < usize::MAX {
        (v.0 + 1) as usize
    } else {
        v.0
    };
    if n == 2 {
        let first = v.1->Some_0;
        let v0 = (n, None::<u32>, v.2, v.3, v.4);
        lemma_l1_check(v0, first);
        lemma_l1_check(spec_check(v0, first).0, c);
    } else if n != 1 {
        lemma_l1_check((n, v.1, v.2, v.3, v.4), c);
    }
}

/// The fold over 8-bit units outside UTF mode never fails (SC1-L1): each
/// unit is one Latin-1 character ([`lemma_l1_push`]).
proof fn lemma_l1_walk(w: Seq<u8>, p: int, t: int, v: RunV)
    requires
        0 <= p,
        t <= w.len(),
        l1_state(v),
    ensures
        walk(w, false, p, t, v) is Some,
    decreases t - p,
{
    if p < t {
        reveal(char_at_spec);
        let r = sr_read(w, false, p);
        assert(r == (w[p] as u32, 1int));
        lemma_l1_push(v, w[p] as u32);
        lemma_l1_walk(w, p + 1, t, spec_push(v, r.0).0);
    }
}

/// SC1-L1 (#1600): outside UTF mode a script run of 8-bit units always
/// passes, from any start to any position within the subject. Every
/// Latin-1 character is Latin, Common or Inherited, with no
/// Script_Extensions set but U+00B7's, which has Latin, and the only
/// digits are the ASCII ones (`uprops::lemma_latin1_props`). So BT-sr's
/// check is a step on, charged as the VM charges it (`spec::sr_cost`).
pub(crate) proof fn lemma_sr_pass_8bit(w: Seq<u8>, start: int, end: int)
    requires
        0 <= start,
        0 <= end <= w.len(),
    ensures
        sr_pass(w, false, start, end),
{
    lemma_l1_walk(w.subrange(0, end), start, end, run_init());
}

/// SC1-L1 over the state model's step (#1600): in an 8-bit program
/// outside UTF mode, a script run's check that the model specifies
/// (`spec::sr_next` is `Some`: its register in the table, and a start
/// before the position not negative, with the position inside the
/// window) goes on.
pub(crate) proof fn lemma_sr_next_8bit(
    prog: super::prog::Program<u8>,
    v: super::spec::AttemptView<u8>,
    c: super::spec::Config,
    reg: u32,
)
    requires
        !prog.utf,
        super::spec::sr_next(prog, v, c, reg) is Some,
    ensures
        super::spec::sr_next(prog, v, c, reg) == Some(true),
{
    if c.regs[reg as int] < c.pos {
        lemma_sr_pass_8bit(v.s, c.regs[reg as int], c.pos);
    }
}

/// The fold over units below 0x80 never fails, in any width and in UTF
/// mode or not (SC1-A, #1600): each such unit is one character by itself
/// (`CodeUnit::lemma_unit_ascii`), and an ASCII character is Latin-1
/// ([`lemma_l1_push`]).
proof fn lemma_ascii_walk<U: CodeUnit>(w: Seq<U>, utf: bool, p: int, t: int, v: RunV)
    requires
        0 <= p,
        t <= w.len(),
        l1_state(v),
        forall|i: int| p <= i < t ==> (#[trigger] w[i]).spec_value() < 0x80,
    ensures
        walk(w, utf, p, t, v) is Some,
    decreases t - p,
{
    if p < t {
        reveal(char_at_spec);
        U::lemma_unit_ascii(w[p]);
        let r = sr_read(w, utf, p);
        assert(r == (w[p].spec_value(), 1int));
        lemma_l1_push(v, w[p].spec_value());
        lemma_ascii_walk(w, utf, p + 1, t, spec_push(v, r.0).0);
    }
}

/// SC1-A (#1600): a script run whose units from its start to the position
/// are all below 0x80 passes, in any width, in UTF mode or not. So a
/// native check may take such a run as SC1-L1's 8-bit one, and leave a
/// run with a unit at or above 0x80 to the VM.
pub(crate) proof fn lemma_sr_pass_ascii<U: CodeUnit>(w: Seq<U>, utf: bool, start: int, end: int)
    requires
        0 <= start,
        0 <= end <= w.len(),
        forall|i: int| start <= i < end ==> (#[trigger] w[i]).spec_value() < 0x80,
    ensures
        sr_pass(w, utf, start, end),
{
    let x = w.subrange(0, end);
    assert forall|i: int| start <= i < end implies (#[trigger] x[i]).spec_value() < 0x80 by {
        assert(x[i] == w[i]);
    }
    lemma_ascii_walk(x, utf, start, end, run_init());
}

/// SC1-A over the state model's step (#1600): a script run's check that the
/// model specifies, whose units from the start in register `reg` to the
/// position are all below 0x80, goes on, in UTF mode or not.
pub(crate) proof fn lemma_sr_next_ascii<U: CodeUnit>(
    prog: super::prog::Program<U>,
    v: super::spec::AttemptView<U>,
    c: super::spec::Config,
    reg: u32,
)
    requires
        super::spec::sr_next(prog, v, c, reg) is Some,
        forall|i: int|
            (reg as int) < c.regs.len() && c.regs[reg as int] <= i < c.pos ==> (#[trigger] v.s[i]).spec_value()
                < 0x80,
    ensures
        super::spec::sr_next(prog, v, c, reg) == Some(true),
{
    if c.regs[reg as int] < c.pos {
        lemma_sr_pass_ascii(v.s, prog.utf, c.regs[reg as int], c.pos);
    }
}

/// What a script run's check naming register `reg` did from `a`, ending
/// as `b` with `r` (VS-sr-b, #1600), as the state model's run induction
/// takes it: a step that went on or backtracks as `spec::sr_next` says
/// over the attempt's view, with the configuration, the stack, the
/// trail and what the view reads kept, and at most the check's cost less
/// one in match calls (`spec::sr_cost`, a call for each unit it read)
/// and no frame or memory more; a limit error is the match limit, which
/// that many calls reach.
pub(crate) open spec fn sr_stepped<'a, 's, U: CodeUnit>(
    a: &Machine<'a, 's, U>,
    b: &Machine<'a, 's, U>,
    r: Result<Step, i32>,
    reg: u32,
) -> bool {
    let w = super::spec::sr_cost(a.config(), reg) - 1;
    &&& r is Ok ==> {
        &&& b.kept_cfg(a)
        &&& b.pos == a.pos
        &&& b.pushed == a.pushed
        &&& b.state.open_look == a.state.open_look
        &&& b.budget.same_limits(a.budget)
        &&& a.budget.spec_match_calls() <= b.budget.spec_match_calls() <= a.budget.spec_match_calls() + w
        &&& (r->Ok_0 is Next || r->Ok_0 is Fail)
        &&& super::spec::sr_next(*a.prog, super::exec::view_c(a), a.config(), reg) == Some(r->Ok_0 is Next)
    }
    &&& r matches Err(e) ==> super::exec::limit_code(e) ==> e == codes::ERROR_MATCHLIMIT
        && a.budget.spec_match_limit() <= a.budget.spec_match_calls() + w && a.over(e, w)
}

/// Runs [`Inst::ScriptRun`]: passes exactly when the run from the start
/// register to the position passes (SC1), and charges a match call for
/// each character it reads.
pub(crate) fn step<U: CodeUnit>(m: &mut Machine<'_, '_, U>, inst: Inst) -> (r: Result<Step, i32>)
    requires
        old(m).window(),
    ensures
        // VS-sr-b: as the state model's run induction takes it.
        inst matches Inst::ScriptRun { reg } ==> sr_stepped(old(m), final(m), r, reg),
        r is Ok ==> final(m).step_rr(old(m)),
        r is Ok ==> inst is ScriptRun,
        r is Ok ==> final(m).pc == old(m).pc,
        r is Ok ==> final(m).state.stack@ == old(m).state.stack@,
        r is Ok ==> final(m).state.open_look == old(m).state.open_look,
        r matches Ok(s) ==> (s is Next && final(m).pos == old(m).pos) || s is Fail,
        inst matches Inst::ScriptRun { reg } ==> (r matches Ok(s) ==> (s is Next <==> sr_pass(
            old(m).whole@,
            old(m).prog.utf,
            old(m).state.regs@[reg as int] as int,
            old(m).pos as int,
        ))),
{
    // (`let Inst::ScriptRun { reg } = inst else`.)
    let reg = match inst {
        Inst::ScriptRun { reg } => reg,
        _ => return Err(INTERNAL),
    };
    let ghost m0 = *m;
    let ri = usize::try_from(reg).map_err(|_| INTERNAL)?;
    let start = m.reg(ri)?;
    let end = m.pos;
    let ghost w = m.whole@;
    let ghost utf = m.prog.utf;
    proof {
        // VS-sr-b: the register the state model reads.
        assert(m0.config().regs[reg as int] == start as int);
    }
    if start >= end {
        // Fewer than one character: nothing to read.
        return Ok(Step::Next);
    }
    let subject = m.subject();
    if end > subject.len() {
        return Err(INTERNAL);
    }
    proof {
        // VS-sr-b: the state model's check over the attempt's view.
        lemma_sr_pass_window(w, subject@.len() as int, utf, start as int, end as int);
        assert(super::exec::view_c(&m0).s == subject@);
    }
    let ghost we = w.subrange(0, end as int);
    proof {
        assert(subject@.subrange(0, end as int) =~= we);
    }
    let slot = m.script_slot(start);
    let ghost runs0 = m.state.runs;
    proof {
        super::exec::lemma_runs_scripts(runs0, m.prog, m.class_low@, m.class_runs@, w);
    }
    let mode = m.prog.utf;
    let (in_table, mut e) = fetch::<U>(&m.state.runs, slot, start, Ghost(w), Ghost(utf));
    let pass = match cached(&e, m.whole, mode, end) {
        Some(pass) => pass,
        None => {
            let (pass, _read) = walk_on(m.budget, m.whole, subject, mode, &mut e, end)?;
            // The walk read `_read` units again, each character it read
            // paid for by a match call (WB1).
            m.reread = Ghost(m.reread@ + _read as nat);
            pass
        },
    };
    if let Some(i) = in_table {
        store::<U>(&mut m.state.runs, i, e, Ghost(w), Ghost(utf));
        proof {
            super::exec::lemma_runs_kept(runs0, m.state.runs, m.prog, m.class_low@, m.class_runs@, w);
        }
    }
    if pass {
        Ok(Step::Next)
    } else {
        Ok(Step::Fail)
    }
}

/// What the attempt learned of the run from `start`: its table entry, or a
/// fresh one where the table has none or gave way (then the check reads
/// from the start each time), and the entry to record it in, if the table
/// has one. The start's home is `slot`; where another start holds it, its
/// second slot is `start` modulo one less than the length, so two starts
/// that share a home, such as starts a power of two apart, keep an entry
/// each. Where both hold other starts the second is taken. An entry names
/// its start, so whatever the slots are, only an entry for `start` is
/// read.
fn fetch<U: CodeUnit>(
    runs: &Runs,
    slot: Option<usize>,
    start: usize,
    Ghost(w): Ghost<Seq<U>>,
    Ghost(utf): Ghost<bool>,
) -> (r: (Option<usize>, SrEntry))
    requires
        runs.table_holds(entry_prop(w, utf)),
        start <= w.len(),
    ensures
        entry_ok(r.1, w, utf),
        r.1.start == start,
        r.0 matches Some(i) ==> (i as int) < runs.spec_table_len(),
{
    let mut e = SrEntry::fresh(start);
    let i = match slot {
        Some(i) if i < runs.table_len() => i,
        _ => return (None, e),
    };
    if let Some(t) = runs.table_get(i) {
        if t.start == start {
            e = t;
        } else {
            return fetch_second::<U>(runs, i, start, Ghost(w), Ghost(utf));
        }
    }
    (Some(i), e)
}

/// [`fetch`] where another start holds the home slot `i`: the second slot,
/// `start` modulo one less than the length. Out of line, so that the common
/// case stays as small as it was.
#[inline(never)]
fn fetch_second<U: CodeUnit>(
    runs: &Runs,
    i: usize,
    start: usize,
    Ghost(w): Ghost<Seq<U>>,
    Ghost(utf): Ghost<bool>,
) -> (r: (Option<usize>, SrEntry))
    requires
        runs.table_holds(entry_prop(w, utf)),
        start <= w.len(),
        (i as int) < runs.spec_table_len(),
    ensures
        entry_ok(r.1, w, utf),
        r.1.start == start,
        r.0 matches Some(i) ==> (i as int) < runs.spec_table_len(),
{
    let e = SrEntry::fresh(start);
    let len = runs.table_len();
    if len < 2 {
        return (Some(i), e);
    }
    let j = start % (len - 1);
    if let Some(t) = runs.table_get(j) {
        if t.start == start {
            return (Some(j), t);
        }
    }
    (Some(j), e)
}

/// Records `e` as what the attempt learned of its run, in entry `slot`.
fn store<U: CodeUnit>(runs: &mut Runs, slot: usize, e: SrEntry, Ghost(w): Ghost<Seq<U>>, Ghost(utf): Ghost<bool>)
    requires
        old(runs).table_holds(entry_prop(w, utf)),
        (slot as int) < old(runs).spec_table_len(),
        entry_ok(e, w, utf),
    ensures
        final(runs).table_holds(entry_prop(w, utf)),
        final(runs).same_table(old(runs)),
        final(runs).spec_bytes() == old(runs).spec_bytes(),
{
    let ghost a = *runs;
    runs.table_put(slot, e);
    proof {
        let p = entry_prop(w, utf);
        assert forall|j: int| #[trigger] runs.table_live(j) implies p(runs.table_at(j)) by {
            if j != slot as int {
                assert(a.table_live(j));
            }
        }
    }
}

/// What entry `e` answers for the run from its start to `end` without a
/// read (SC1): fail when a failing end is at or before `end`, pass when
/// `end` is a boundary at or before the furthest end known to pass, and
/// nothing otherwise.
fn cached<U: CodeUnit>(e: &SrEntry, whole: &[U], utf: bool, end: usize) -> (r: Option<bool>)
    requires
        entry_ok(*e, whole@, utf),
        e.start != usize::MAX,
        e.start < end <= whole@.len(),
    ensures
        r matches Some(pass) ==> (pass <==> sr_pass(whole@, utf, e.start as int, end as int)),
{
    let ghost w = whole@;
    if let Some(f) = e.fail {
        if f <= end {
            proof {
                lemma_walk_fail(w, utf, f as int, end as int, e.start as int, run_init());
            }
            return Some(false);
        }
    }
    if end <= e.pass && (end == e.pass || boundary(whole, utf, end)) {
        proof {
            if end < e.pass {
                lemma_walk_shrink(w, utf, end as int, e.pass as int, e.start as int, run_init(), rv(e.run));
            }
        }
        return Some(true);
    }
    None
}

/// Checks the run from `e`'s start to `end` by reading (SC1): on from
/// the furthest end known to pass, or from the start when `end` is inside
/// a character before it. Charges a match call for each character read,
/// records in `e` each boundary it passes and the boundary where it
/// fails, and answers whether the run passes and how many units it read:
/// one match call for each character, each one to four units.
fn walk_on<U: CodeUnit>(
    budget: &mut crate::budget::Budget,
    whole: &[U],
    subject: &[U],
    utf: bool,
    e: &mut SrEntry,
    end: usize,
) -> (r: Result<(bool, usize), i32>)
    requires
        entry_ok(*old(e), whole@, utf),
        old(e).start != usize::MAX,
        old(e).start < end <= subject@.len(),
        end <= whole@.len(),
        subject@.subrange(0, end as int) == whole@.subrange(0, end as int),
    ensures
        final(budget).same_limits(old(budget)),
        // VS-sr-b: a limit error is the match limit, which a call for each
        // unit from the start reaches.
        r matches Err(x) ==> (x == codes::ERROR_MATCHLIMIT && old(budget).spec_match_limit() <= old(
            budget,
        ).spec_match_calls() + (end - old(e).start)) || !super::exec::limit_code(x),
        r matches Ok((pass, read)) ==> {
            &&& pass <==> sr_pass(whole@, utf, old(e).start as int, end as int)
            &&& 0 < read <= end
            &&& read <= end - old(e).start
            &&& old(budget).spec_match_calls() < final(budget).spec_match_calls()
            &&& final(budget).spec_match_calls() <= final(budget).spec_match_limit()
            &&& final(budget).spec_match_calls() - old(budget).spec_match_calls() <= read
            &&& read <= 4 * (final(budget).spec_match_calls() - old(budget).spec_match_calls())
            &&& entry_ok(*final(e), whole@, utf)
            &&& final(e).start == old(e).start
        },
{
    let ghost w = whole@;
    let ghost we = w.subrange(0, end as int);
    let start = e.start;
    let resume = e.pass < end;
    let from = if resume {
        e.pass
    } else {
        start
    };
    let mut run = if resume {
        e.run
    } else {
        Run::init()
    };
    proof {
        if resume && e.pass > start {
            lemma_walk_extend(w, utf, e.pass as int, end as int, start as int, run_init(), rv(e.run));
        }
    }
    let mut chars = Chars { subject, pos: from, end, utf };
    // (A `while let Some(c) = chars.next_char()?` loop.)
    loop
        invariant
            budget.same_limits(old(budget)),
            chars.pos == from ==> budget.spec_match_calls() == old(budget).spec_match_calls(),
            chars.pos != from ==> old(budget).spec_match_calls() < budget.spec_match_calls(),
            budget.spec_match_calls() == old(budget).spec_match_calls() || budget.spec_match_calls()
                <= budget.spec_match_limit(),
            old(budget).spec_match_calls() <= budget.spec_match_calls(),
            budget.spec_match_calls() - old(budget).spec_match_calls() <= chars.pos - from,
            chars.pos - from <= 4 * (budget.spec_match_calls() - old(budget).spec_match_calls()),
            chars.end == end,
            chars.utf == utf,
            chars.subject == subject,
            subject@.subrange(0, end as int) == we,
            we == w.subrange(0, end as int),
            w == whole@,
            end <= subject@.len(),
            end <= w.len(),
            start <= from <= chars.pos <= end,
            from < end,
            entry_ok(*e, w, utf),
            e.start == start,
            start != usize::MAX,
            walk(we, utf, start as int, chars.pos as int, run_init()) == Some((rv(run), chars.pos as int)),
        ensures
            chars.pos == end,
        decreases end - chars.pos,
    {
        let ghost p = chars.pos as int;
        let c = match chars.next_char()? {
            Some(c) => c,
            None => break,
        };
        budget.charge_match()?;
        let ghost x = rv(run);
        let ok = run.push(c);
        proof {
            lemma_read_bounds(we, utf, p);
        }
        if !ok {
            proof {
                lemma_walk_split(we, utf, start as int, p, end as int, run_init(), x);
                assert(walk(we, utf, p, end as int, x) is None);
            }
            if boundary(whole, utf, chars.pos) {
                proof {
                    let q = chars.pos as int;
                    lemma_walk_cut(w, utf, q, end as int, start as int, p, run_init(), x);
                    lemma_read_cut(w, utf, q, end as int, p);
                    lemma_walk_split(w.subrange(0, q), utf, start as int, p, q, run_init(), x);
                    assert(walk(w.subrange(0, q), utf, p, q, x) is None);
                }
                e.fail = Some(chars.pos);
            }
            return Ok((false, chars.pos - from));
        }
        proof {
            lemma_walk_step(we, utf, start as int, p, run_init(), x, rv(run));
        }
        if e.pass < chars.pos && boundary(whole, utf, chars.pos) {
            proof {
                let q = chars.pos as int;
                lemma_walk_cut(w, utf, q, end as int, start as int, q, run_init(), rv(run));
            }
            e.pass = chars.pos;
            e.run = run;
        }
    }
    if e.pass < end && boundary(whole, utf, end) {
        e.pass = end;
        e.run = run;
    }
    Ok((true, end - from))
}

/// The characters of `subject[pos..end]`.
struct Chars<'s, U> {
    subject: &'s [U],
    pos: usize,
    end: usize,
    utf: bool,
}

impl<U: CodeUnit> Chars<'_, U> {
    /// The next character, or `None` at the end. An invalid UTF sequence
    /// is one unit with a value above U+10FFFF (script Unknown).
    fn next_char(&mut self) -> (r: Result<Option<u32>, i32>)
        ensures
            r matches Err(e) ==> e == INTERNAL,
            final(self).end == old(self).end,
            final(self).utf == old(self).utf,
            final(self).subject == old(self).subject,
            old(self).pos <= final(self).pos,
            r matches Ok(None) ==> old(self).end <= old(self).pos && final(self).pos == old(self).pos,
            r matches Ok(Some(_)) ==> old(self).pos < final(self).pos <= old(self).end,
            r matches Ok(Some(c)) ==> (old(self).end <= old(self).subject@.len() ==> (c, final(self).pos
                - old(self).pos) == sr_read(
                old(self).subject@.subrange(0, old(self).end as int),
                old(self).utf,
                old(self).pos as int,
            )),
    {
        if self.pos >= self.end {
            return Ok(None);
        }
        let &u = self.subject.get(self.pos).ok_or(INTERNAL)?;
        let ghost w = self.subject@.subrange(0, self.end as int);
        proof {
            reveal(char_at_spec);
            if self.end <= self.subject@.len() {
                assert(w[self.pos as int] == u);
            }
        }
        let (c, len) = if !self.utf || u.is_single() {
            (u.value(), 1)
        } else {
            let window = prefix(self.subject, self.end).ok_or(INTERNAL)?;
            unicode::decode(window, self.pos)?.unwrap_or((u32::MAX, 1))
        };
        self.pos = self.pos.checked_add(len).ok_or(INTERNAL)?;
        Ok(Some(c))
    }
}

/// Upstream's `require_state`.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub(crate) enum Require {
    /// No character with a script seen yet (`SCRIPT_UNSET`).
    #[default]
    Unset,
    /// Only Han so far (`SCRIPT_HANPENDING`).
    HanPending,
    /// Han with Hiragana and Katakana (`SCRIPT_HANHIRAKATA`).
    HanHiraKata,
    /// Han with Bopomofo (`SCRIPT_HANBOPOMOFO`).
    HanBopomofo,
    /// Han with Hangul (`SCRIPT_HANHANGUL`).
    HanHangul,
    /// Any script in the required map (`SCRIPT_MAP`).
    Map,
}

/// The state of a script-run check, fed one character at a time.
#[derive(Clone, Copy, Debug, Default)]
struct Run {
    /// Characters seen.
    count: usize,
    /// The first character, checked once a second one arrives (a single
    /// character is always a run).
    first: Option<u32>,
    state: Require,
    require_map: Map,
    /// The '9' of the digit set in use, once a digit was seen.
    digit_set: Option<u32>,
}

/// [`Run`], in specifications: its fields, with the map as a sequence.
#[cfg(verus_keep_ghost)]
type RunV = (usize, Option<u32>, Require, Seq<u32>, Option<u32>);

/// The view of a [`Run`].
spec fn rv(r: Run) -> RunV {
    (r.count, r.first, r.state, r.require_map@, r.digit_set)
}

/// The state before any character.
spec fn run_init() -> RunV {
    (0, None, Require::Unset, seq![0u32, 0u32, 0u32, 0u32, 0u32, 0u32], None)
}

/// [`Run::push`], in specifications: the state after `c` and whether the
/// characters so far are still a script run.
spec fn spec_push(v: RunV, c: u32) -> (RunV, bool) {
    let n: usize = if v.0 < usize::MAX {
        (v.0 + 1) as usize
    } else {
        v.0
    };
    if n == 1 {
        ((n, Some(c), v.2, v.3, v.4), true)
    } else if n == 2 {
        match v.1 {
            Some(first) => {
                let (v1, ok) = spec_check((n, None, v.2, v.3, v.4), first);
                if ok {
                    spec_check(v1, c)
                } else {
                    (v1, false)
                }
            },
            None => ((n, None, v.2, v.3, v.4), false),
        }
    } else {
        spec_check((n, v.1, v.2, v.3, v.4), c)
    }
}

/// [`Run::check`], in specifications.
spec fn spec_check(v: RunV, c: u32) -> (RunV, bool) {
    let rec = uprops::spec_props(c);
    let script = rec.script;
    if script == Script::Unknown {
        (v, false)
    } else {
        let scx = rec.spec_scx_bits();
        let has_scx = (scx[0] | scx[1] | scx[2] | scx[3]) != 0;
        let common = script == Script::Common || script == Script::Inherited;
        let (v1, ok1) = if has_scx || !common {
            let base = seq![scx[0], scx[1], scx[2], scx[3], 0u32, 0u32];
            let map = if !common {
                spec_set(base, script)
            } else {
                base
            };
            spec_require(v, script, map)
        } else {
            (v, true)
        };
        if !ok1 {
            (v1, false)
        } else if rec.category == GeneralCategory::Nd {
            let set = spec_digit_set(c);
            match v1.4 {
                None => ((v1.0, v1.1, v1.2, v1.3, Some(set)), true),
                Some(s) => (v1, s == set),
            }
        } else {
            (v1, true)
        }
    }
}

/// The script part of [`Run::check`], in specifications: the state after
/// a character of `script` with the script map `map`.
spec fn spec_require(v: RunV, script: Script, map: Seq<u32>) -> (RunV, bool) {
    match v.2 {
        Require::Unset => (spec_require_for(v, script, map), true),
        Require::HanPending => if script != Script::Han {
            let bopomofo = in_map(map, Script::Bopomofo as u8 as int);
            let hira = in_map(map, Script::Hiragana as u8 as int);
            let kata = in_map(map, Script::Katakana as u8 as int);
            let hangul = in_map(map, Script::Hangul as u8 as int);
            if !(bopomofo || hira || kata || hangul) {
                (v, false)
            } else if bopomofo && !hira && !kata && !hangul {
                ((v.0, v.1, Require::HanBopomofo, v.3, v.4), true)
            } else if hira && kata && !bopomofo && !hangul {
                ((v.0, v.1, Require::HanHiraKata, v.3, v.4), true)
            } else {
                (v, true)
            }
        } else {
            (v, true)
        },
        Require::HanHiraKata => (v, in_map(map, Script::Han as u8 as int) || in_map(map, Script::Hiragana as u8 as int)
            || in_map(map, Script::Katakana as u8 as int)),
        Require::HanBopomofo => (v, in_map(map, Script::Han as u8 as int) || in_map(map, Script::Bopomofo as u8 as int)),
        Require::HanHangul => (v, in_map(map, Script::Han as u8 as int) || in_map(map, Script::Hangul as u8 as int)),
        Require::Map => {
            let r = v.3;
            if ((r[0] & map[0]) | (r[1] & map[1]) | (r[2] & map[2]) | (r[3] & map[3]) | (r[4] & map[4]) | (r[5]
                & map[5])) == 0 {
                (v, false)
            } else {
                match script {
                    Script::Han | Script::Hiragana | Script::Katakana | Script::Bopomofo | Script::Hangul => (
                        spec_require_for(v, script, map),
                        true,
                    ),
                    _ => (
                        (
                            v.0,
                            v.1,
                            v.2,
                            seq![
                                r[0] & map[0],
                                r[1] & map[1],
                                r[2] & map[2],
                                r[3] & map[3],
                                r[4] & map[4],
                                r[5] & map[5],
                            ],
                            v.4,
                        ),
                        true,
                    ),
                }
            }
        },
    }
}

/// [`Run::require_for`], in specifications.
spec fn spec_require_for(v: RunV, script: Script, map: Seq<u32>) -> RunV {
    match script {
        Script::Han => (v.0, v.1, Require::HanPending, v.3, v.4),
        Script::Hiragana | Script::Katakana => (v.0, v.1, Require::HanHiraKata, v.3, v.4),
        Script::Bopomofo => (v.0, v.1, Require::HanBopomofo, v.3, v.4),
        Script::Hangul => (v.0, v.1, Require::HanHangul, v.3, v.4),
        _ => (v.0, v.1, Require::Map, map, v.4),
    }
}

impl Run {
    /// The state before any character (`Run::default()`).
    fn init() -> (r: Run)
        ensures
            rv(r) == run_init(),
    {
        let r = Run { count: 0, first: None, state: Require::Unset, require_map: [0; MAP_WORDS], digit_set: None };
        assert(r.require_map@ =~= seq![0u32, 0u32, 0u32, 0u32, 0u32, 0u32]);
        r
    }

    /// Adds character `c`; false when the characters so far are no longer
    /// a script run.
    fn push(&mut self, c: u32) -> (r: bool)
        ensures
            old(self).count == 0 ==> r,
            r == spec_push(rv(*old(self)), c).1,
            r ==> rv(*final(self)) == spec_push(rv(*old(self)), c).0,
    {
        self.count = self.count.saturating_add(1);
        match self.count {
            1 => {
                self.first = Some(c);
                true
            },
            2 => match self.first.take() {
                Some(first) => self.check(first) && self.check(c),
                None => false,
            },
            _ => self.check(c),
        }
    }

    /// One iteration of upstream's checking loop.
    fn check(&mut self, c: u32) -> (r: bool)
        ensures
            final(self).count == old(self).count,
            r == spec_check(rv(*old(self)), c).1,
            r ==> rv(*final(self)) == spec_check(rv(*old(self)), c).0,
    {
        let rec = uprops::props(c);
        let script = rec.script;
        if script == Script::Unknown {
            return false;
        }
        let scx = rec.script_extension_bits();
        // (`scx.iter().any(|&w| w != 0)`, as one test.)
        let has_scx = (scx[0] | scx[1] | scx[2] | scx[3]) != 0;
        let common = matches!(script, Script::Common | Script::Inherited);
        if has_scx || !common {
            // (`scx` copied over the start of a zeroed map.)
            let mut map: Map = [scx[0], scx[1], scx[2], scx[3], 0, 0];
            if !common {
                set(&mut map, script);
            }
            if !self.require(script, &map) {
                return false;
            }
        }
        if rec.category == GeneralCategory::Nd {
            let set = digit_set(c);
            match self.digit_set {
                None => self.digit_set = Some(set),
                Some(s) => {
                    if s != set {
                        return false;
                    }
                },
            }
        }
        true
    }

    /// The script part of one iteration: the state after a character of
    /// `script` with the script map `map`.
    fn require(&mut self, script: Script, map: &Map) -> (r: bool)
        ensures
            final(self).count == old(self).count,
            final(self).digit_set == old(self).digit_set,
            r == spec_require(rv(*old(self)), script, map@).1,
            r ==> rv(*final(self)) == spec_require(rv(*old(self)), script, map@).0,
    {
        match self.state {
            Require::Unset => self.require_for(script, map),
            Require::HanPending => {
                if script != Script::Han {
                    let bopomofo = bit(map, Script::Bopomofo);
                    let hira = bit(map, Script::Hiragana);
                    let kata = bit(map, Script::Katakana);
                    let hangul = bit(map, Script::Hangul);
                    if !(bopomofo || hira || kata || hangul) {
                        return false;
                    }
                    if bopomofo && !hira && !kata && !hangul {
                        self.state = Require::HanBopomofo;
                    } else if hira && kata && !bopomofo && !hangul {
                        self.state = Require::HanHiraKata;
                    }
                    // Otherwise it goes with all of them: still pending.
                }
            },
            Require::HanHiraKata => {
                if !(bit(map, Script::Han) || bit(map, Script::Hiragana) || bit(map, Script::Katakana)) {
                    return false;
                }
            },
            Require::HanBopomofo => {
                if !(bit(map, Script::Han) || bit(map, Script::Bopomofo)) {
                    return false;
                }
            },
            Require::HanHangul => {
                if !(bit(map, Script::Han) || bit(map, Script::Hangul)) {
                    return false;
                }
            },
            Require::Map => {
                // Some script in both maps.
                let r = self.require_map;
                if ((r[0] & map[0]) | (r[1] & map[1]) | (r[2] & map[2]) | (r[3] & map[3]) | (r[4] & map[4]) | (r[5] & map[5])) == 0 {
                    return false;
                }
                match script {
                    Script::Han
                    | Script::Hiragana
                    | Script::Katakana
                    | Script::Bopomofo
                    | Script::Hangul => self.require_for(script, map),
                    _ => {
                        self.require_map = [
                            r[0] & map[0],
                            r[1] & map[1],
                            r[2] & map[2],
                            r[3] & map[3],
                            r[4] & map[4],
                            r[5] & map[5],
                        ];
                    },
                }
            },
        }
        true
    }

    /// The state after the first significant character, or after a
    /// character of one of the scripts that go with Han in the map state.
    fn require_for(&mut self, script: Script, map: &Map)
        ensures
            final(self).count == old(self).count,
            final(self).digit_set == old(self).digit_set,
            rv(*final(self)) == spec_require_for(rv(*old(self)), script, map@),
    {
        self.state = match script {
            Script::Han => Require::HanPending,
            Script::Hiragana | Script::Katakana => Require::HanHiraKata,
            Script::Bopomofo => Require::HanBopomofo,
            Script::Hangul => Require::HanHangul,
            _ => {
                self.require_map = *map;
                Require::Map
            },
        };
    }
}

/// Whether bit `i` of `map` is set (bit `i % 32` of word `i / 32`).
spec fn in_map(map: Seq<u32>, i: int) -> bool {
    0 <= i < 32 * MAP_WORDS && (map[i / 32] >> ((i % 32) as usize)) & 1 != 0
}

/// [`set`], in specifications: `map` with script `s`'s bit set.
spec fn spec_set(map: Seq<u32>, s: Script) -> Seq<u32> {
    let i = s as u8 as int;
    if i / 32 < MAP_WORDS {
        map.update(i / 32, map[i / 32] | (1u32 << ((i % 32) as usize)))
    } else {
        map
    }
}

/// Adds script `s` to `map`, and nothing else.
fn set(map: &mut Map, s: Script)
    ensures
        final(map)@ == spec_set(old(map)@, s),
        (s as u8) < 32 * MAP_WORDS ==> in_map(final(map)@, s as u8 as int),
        forall|j: int| j != s as u8 as int ==> in_map(final(map)@, j) == in_map(old(map)@, j),
{
    let i = usize::from(s as u8);
    if let Some(w) = map.get_mut(i / 32) {
        *w |= 1 << (i % 32);
    }
    proof {
        let k = i as int;
        assert forall|j: int| j != k implies in_map(final(map)@, j) == in_map(old(map)@, j) by {
            if 0 <= j < 32 * MAP_WORDS && j / 32 == k / 32 {
                let w = old(map)[k / 32];
                let a = (k % 32) as usize;
                let b = (j % 32) as usize;
                assert(a != b);
                assert(((w | (1u32 << a)) >> b) & 1 == (w >> b) & 1) by (bit_vector)
                    requires
                        a < 32,
                        b < 32,
                        a != b,
                ;
            }
        }
        if k < 32 * MAP_WORDS {
            let w = old(map)[k / 32];
            let a = (k % 32) as usize;
            assert(((w | (1u32 << a)) >> a) & 1 != 0) by (bit_vector)
                requires
                    a < 32,
            ;
        }
    }
}

/// Whether script `s` is in `map`.
fn bit(map: &Map, s: Script) -> (r: bool)
    ensures
        r == in_map(map@, s as u8 as int),
{
    let i = usize::from(s as u8);
    map.get(i / 32).is_some_and(
        |&w: &u32| -> (b: bool)
            ensures
                b == ((w >> (i % 32)) & 1 != 0),
            { (w >> (i % 32)) & 1 != 0 },
    )
}

/// The index of the first '9' in `DIGIT_NINES` from `i` on that is not
/// below `c`, or the table's length.
spec fn first_nine(c: u32, i: int) -> int
    decreases 77 - i,
{
    if i >= 77 {
        77
    } else if DIGIT_NINES@[i] >= c {
        i
    } else {
        first_nine(c, i + 1)
    }
}

/// [`digit_set`], in specifications.
spec fn spec_digit_set(c: u32) -> u32 {
    let i = first_nine(c, 0);
    if i < 77 {
        DIGIT_NINES@[i]
    } else {
        DIGIT_NINES@[76]
    }
}

/// The digit set of decimal digit `c`: the '9' of its set of ten, the
/// first in the ascending table that is not below `c`. A value above every
/// set (impossible for an Nd character) gets the last one, as upstream's
/// binary chop does.
fn digit_set(c: u32) -> (r: u32)
    ensures
        r == spec_digit_set(c),
{
    // (`DIGIT_NINES.partition_point(|&nine| nine < c)`, as a scan: the
    // first set, the ASCII digits, is the common case.)
    let mut i: usize = 0;
    while i < DIGIT_NINES.len() && DIGIT_NINES[i] < c
        invariant
            i <= 77,
            first_nine(c, i as int) == first_nine(c, 0),
        decreases 77 - i,
    {
        i += 1;
    }
    if i < DIGIT_NINES.len() {
        DIGIT_NINES[i]
    } else {
        DIGIT_NINES[76]
    }
}

} // verus!

/// The fold of `sr_pass` over the characters `chars` (`Run::push`, which
/// SC1 proves is `spec_push`), for `vm::ref_model`'s transcription of the
/// script-run arm (VS-sr).
#[cfg(test)]
pub(crate) fn run_passes(chars: &[u32]) -> bool {
    let mut run = Run::default();
    chars.iter().all(|&c| run.push(c))
}

#[cfg(test)]
mod tests {
    use super::*;

    fn is_run(s: &str) -> bool {
        let mut run = Run::default();
        s.chars().all(|c| run.push(u32::from(c)))
    }

    #[test]
    fn digit_sets_match_tables() {
        // Every '9' ends ten consecutive Nd characters, and every Nd
        // character is in one of those sets.
        for &nine in &DIGIT_NINES {
            for c in nine - 9..=nine {
                assert_eq!(
                    uprops::props(c).category,
                    GeneralCategory::Nd,
                    "{c:#x} in the set ending {nine:#x}"
                );
            }
        }
        for c in 0..=0x10ffff {
            if uprops::props(c).category == GeneralCategory::Nd {
                let nine = digit_set(c);
                assert!(nine >= c && nine - c <= 9, "{c:#x} gets set {nine:#x}");
                assert_eq!(nine, DIGIT_NINES[DIGIT_NINES.partition_point(|&n| n < c)]);
            }
        }
        assert!(DIGIT_NINES.windows(2).all(|w| w[1] - w[0] >= 10));
    }

    #[test]
    fn runs() {
        assert!(is_run(""));
        assert!(is_run("\u{10ffff}"));
        assert!(is_run("abcd"));
        assert!(is_run("\u{2e80}\u{2fa1d}\u{3041}\u{30a1}"));
        assert!(is_run("\u{1100}\u{2e80}\u{2e80}\u{1101}"));
        assert!(is_run("\u{0300}cd!"));
        assert!(is_run("\u{0391}12\u{03a9}"));
        assert!(is_run("\u{0600}\u{0660}\u{0669}\u{1eef1}"));
        assert!(!is_run("a\u{0391}"));
        assert!(!is_run("\u{0660}1"));
        assert!(!is_run("a\u{0378}"));
        assert!(!is_run("\u{3041}\u{3105}"));
        // Upstream stays "pending" after Han then Hangul, so Hiragana
        // still passes.
        assert!(is_run("\u{2e80}\u{1100}\u{3041}"));
    }
}
