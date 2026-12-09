//! The shift DFA behind [`is_valid`] (#261, #351), the fast path of
//! [`validate`](super::validate), and its proof that it accepts exactly
//! valid UTF-8 (T1c).

use super::is_continuation;
#[cfg(verus_keep_ghost)]
use super::lemma_form;
use vstd::prelude::*;
#[cfg(verus_keep_ghost)]
use vstd::utf8::{is_continuation_byte, pop_first_scalar, valid_first_scalar, valid_utf8};

verus! {

// The DFA behind `is_valid` (#261): a shift DFA. Each state is a bit
// offset, a multiple of 6 below 64; the row of `TABLE` for byte `b` holds,
// at bits `s..s + 6`, the state `b` leads to from state `s`. So one step
// is a table load (which does not depend on the state) and a shift, and
// the dependency chain from byte to byte is one shift. Only the low 6 bits
// of a state are meaningful; the bits above are the rest of the row and
// are masked off when the state is used.

/// Not UTF-8 whatever follows. 0, so the transitions a row does not name
/// lead here and it leads only to itself.
const ERROR: u64 = 0;
/// At a character boundary.
const ACCEPT: u64 = 6;
/// 1, 2 or 3 continuation bytes (`80..=BF`) to go.
const CONT1: u64 = 12;
const CONT2: u64 = 18;
const CONT3: u64 = 24;
/// After `E0`: `A0..=BF` (not overlong), then one more.
const AFTER_E0: u64 = 30;
/// After `ED`: `80..=9F` (not a surrogate), then one more.
const AFTER_ED: u64 = 36;
/// After `F0`: `90..=BF` (not overlong), then two more.
const AFTER_F0: u64 = 42;
/// After `F4`: `80..=8F` (at most U+10FFFF), then two more.
const AFTER_F4: u64 = 48;

/// The `(from, to)` transitions on byte `b`: RFC 3629's table of well-formed
/// byte sequences (Unicode 3.9, table 3-7).
const fn transitions(b: u8) -> &'static [(u64, u64)] {
    match b {
        0x00..=0x7f => &[(ACCEPT, ACCEPT)],
        0x80..=0x8f => &[
            (CONT1, ACCEPT),
            (CONT2, CONT1),
            (CONT3, CONT2),
            (AFTER_ED, CONT1),
            (AFTER_F4, CONT2),
        ],
        0x90..=0x9f => &[
            (CONT1, ACCEPT),
            (CONT2, CONT1),
            (CONT3, CONT2),
            (AFTER_ED, CONT1),
            (AFTER_F0, CONT2),
        ],
        0xa0..=0xbf => &[
            (CONT1, ACCEPT),
            (CONT2, CONT1),
            (CONT3, CONT2),
            (AFTER_E0, CONT1),
            (AFTER_F0, CONT2),
        ],
        0xc2..=0xdf => &[(ACCEPT, CONT1)],
        0xe0 => &[(ACCEPT, AFTER_E0)],
        0xe1..=0xec | 0xee..=0xef => &[(ACCEPT, CONT2)],
        0xed => &[(ACCEPT, AFTER_ED)],
        0xf0 => &[(ACCEPT, AFTER_F0)],
        0xf1..=0xf3 => &[(ACCEPT, CONT3)],
        0xf4 => &[(ACCEPT, AFTER_F4)],
        // C0, C1, F5..=FF: never in UTF-8.
        _ => &[],
    }
}

} // verus!

/// One row per byte value, built at compile time from [`transitions`].
const TABLE: [u64; 256] = {
    let mut table = [0u64; 256];
    let mut b: u8 = 0;
    loop {
        let ts = transitions(b);
        let mut i = 0;
        while i < ts.len() {
            let (from, to) = ts[i];
            table[b as usize] |= to << from;
            i += 1;
        }
        if b == u8::MAX {
            break;
        }
        b += 1;
    }
    table
};

verus! {

/// The DFA's states: the values [`dfa_step`] reads (`state & 63`) and
/// leads to.
spec fn dfa_state(s: u64) -> bool {
    ||| s == ERROR
    ||| s == ACCEPT
    ||| s == CONT1
    ||| s == CONT2
    ||| s == CONT3
    ||| s == AFTER_E0
    ||| s == AFTER_ED
    ||| s == AFTER_F0
    ||| s == AFTER_F4
}

/// The DFA's transition on byte `b` from state `s`, as [`transitions`]
/// lists them (RFC 3629's table 3-7); `ERROR` where it names none.
spec fn dstep(s: u64, b: u8) -> u64 {
    if s == ACCEPT {
        if b <= 0x7f {
            ACCEPT
        } else if 0xc2 <= b <= 0xdf {
            CONT1
        } else if b == 0xe0 {
            AFTER_E0
        } else if (0xe1 <= b <= 0xec) || (0xee <= b <= 0xef) {
            CONT2
        } else if b == 0xed {
            AFTER_ED
        } else if b == 0xf0 {
            AFTER_F0
        } else if 0xf1 <= b <= 0xf3 {
            CONT3
        } else if b == 0xf4 {
            AFTER_F4
        } else {
            ERROR
        }
    } else if s == CONT1 {
        if 0x80 <= b <= 0xbf {
            ACCEPT
        } else {
            ERROR
        }
    } else if s == CONT2 {
        if 0x80 <= b <= 0xbf {
            CONT1
        } else {
            ERROR
        }
    } else if s == CONT3 {
        if 0x80 <= b <= 0xbf {
            CONT2
        } else {
            ERROR
        }
    } else if s == AFTER_E0 {
        if 0xa0 <= b <= 0xbf {
            CONT1
        } else {
            ERROR
        }
    } else if s == AFTER_ED {
        if 0x80 <= b <= 0x9f {
            CONT1
        } else {
            ERROR
        }
    } else if s == AFTER_F0 {
        if 0x90 <= b <= 0xbf {
            CONT2
        } else {
            ERROR
        }
    } else if s == AFTER_F4 {
        if 0x80 <= b <= 0x8f {
            CONT2
        } else {
            ERROR
        }
    } else {
        ERROR
    }
}

/// [`dstep`], run: what `tests` compare [`TABLE`] with.
#[cfg_attr(not(test), allow(dead_code))]
fn dstep_exec(s: u64, b: u8) -> (r: u64)
    ensures
        r == dstep(s, b),
{
    if s == ACCEPT {
        match b {
            0x00..=0x7f => ACCEPT,
            0xc2..=0xdf => CONT1,
            0xe0 => AFTER_E0,
            0xe1..=0xec | 0xee..=0xef => CONT2,
            0xed => AFTER_ED,
            0xf0 => AFTER_F0,
            0xf1..=0xf3 => CONT3,
            0xf4 => AFTER_F4,
            _ => ERROR,
        }
    } else if s == CONT1 {
        match b {
            0x80..=0xbf => ACCEPT,
            _ => ERROR,
        }
    } else if s == CONT2 {
        match b {
            0x80..=0xbf => CONT1,
            _ => ERROR,
        }
    } else if s == CONT3 {
        match b {
            0x80..=0xbf => CONT2,
            _ => ERROR,
        }
    } else if s == AFTER_E0 {
        match b {
            0xa0..=0xbf => CONT1,
            _ => ERROR,
        }
    } else if s == AFTER_ED {
        match b {
            0x80..=0x9f => CONT1,
            _ => ERROR,
        }
    } else if s == AFTER_F0 {
        match b {
            0x90..=0xbf => CONT2,
            _ => ERROR,
        }
    } else if s == AFTER_F4 {
        match b {
            0x80..=0x8f => CONT2,
            _ => ERROR,
        }
    } else {
        ERROR
    }
}

/// The DFA run over `x` from `s`, a byte at a time.
spec fn dfa(s: u64, x: Seq<u8>) -> u64
    decreases x.len(),
{
    if x.len() == 0 {
        s
    } else {
        dstep(dfa(s, x.drop_last()), x.last())
    }
}

/// The DFA's state after `b` from `state`.
///
/// Trusted (SEAMS.md S-vu10): [`TABLE`], built at compile time from
/// [`transitions`], holds `dstep` at each state's bits; the test
/// `table_is_dstep` checks every byte and state.
#[cfg_attr(any(), discharged_by = "kani")]
#[verifier::external_body]
#[inline(always)]
fn dfa_step(state: u64, b: u8) -> (r: u64)
    ensures
        dfa_state(state & 63) ==> r & 63 == dstep(state & 63, b),
{
    // `& 63`: the state is in the low 6 bits (and the shift cannot
    // overflow); the hardware masks the shift amount anyway, so this costs
    // nothing.
    TABLE[usize::from(b)] >> (state & 63)
}

/// The size of the blocks the DFA skips when they are all ASCII.
const BLOCK: usize = 64;

/// Runs the DFA over `bytes` from `state`.
// A range `for` whose index the proof names; `skip` says why not a `while`.
#[allow(clippy::needless_range_loop)]
#[inline(always)]
fn feed(state: u64, bytes: &[u8]) -> (r: u64)
    requires
        dfa_state(state & 63),
    ensures
        r & 63 == dfa(state & 63, bytes@),
{
    // (A `bytes.iter().fold(state, ..)`.)
    let mut s = state;
    for i in 0..bytes.len()
        invariant
            dfa_state(state & 63),
            s & 63 == dfa(state & 63, bytes@.subrange(0, i as int)),
    {
        proof {
            lemma_dfa_state(state & 63, bytes@.subrange(0, i as int));
        }
        s = dfa_step(s, bytes[i]);
        proof {
            assert(bytes@.subrange(0, i + 1).drop_last() =~= bytes@.subrange(0, i as int));
        }
    }
    proof {
        assert(bytes@.subrange(0, bytes@.len() as int) =~= bytes@);
    }
    s
}

/// Whether a block can be skipped: it is all ASCII and starts at a
/// character boundary, so it leaves the state at `ACCEPT`. The ASCII test
/// comes first: it does not wait for the state, and its branch is
/// predictable on any one kind of text.
// A range `for` whose index the proof names; the body says why not a `while`.
#[allow(clippy::needless_range_loop)]
#[inline(always)]
fn skip(state: u64, block: &[u8; BLOCK]) -> (r: bool)
    ensures
        r ==> state & 63 == ACCEPT && dfa(ACCEPT, block@) == ACCEPT,
{
    // (A `block.iter().fold(0, |acc, &b| acc | b)`.) The DFA's loops are
    // range `for`s, not `while`s over a counter: with the `while` form this
    // test, the hot path on ASCII text, compiled to slower code (up to 17%
    // on x86_64).
    let mut acc: u8 = 0;
    for j in 0..BLOCK
        invariant
            block@.len() == BLOCK,
            acc < 0x80 ==> forall|t: int| 0 <= t < j ==> #[trigger] block@[t] < 0x80,
    {
        let b = block[j];
        proof {
            assert((acc | b) < 0x80u8 ==> acc < 0x80u8 && b < 0x80u8) by (bit_vector);
        }
        acc |= b;
    }
    let r = acc < 0x80 && state & 63 == ACCEPT;
    proof {
        if r {
            lemma_dfa_ascii(block@);
        }
    }
    r
}

/// `<[u8]>::is_ascii` on the tail of a run.
fn tail_ascii(bytes: &[u8]) -> (r: bool)
    ensures
        r ==> dfa(ACCEPT, bytes@) == ACCEPT,
{
    let r = bytes.is_ascii();
    proof {
        if r {
            lemma_dfa_ascii(bytes@);
        }
    }
    r
}

/// Runs the DFA over `bytes` from `state` in blocks, skipping the blocks
/// [`skip`] allows and stopping at `ERROR`.
// A range `for` whose index the proof names; `skip` says why not a `while`.
#[allow(clippy::needless_range_loop)]
fn run(state: u64, bytes: &[u8]) -> (r: u64)
    requires
        dfa_state(state & 63),
    ensures
        r & 63 == dfa(state & 63, bytes@),
{
    let ghost s0 = state & 63;
    let mut st = state;
    let (blocks, tail) = bytes.as_chunks::<BLOCK>();
    // (A `for block in blocks` loop.)
    for k in 0..blocks.len()
        invariant
            dfa_state(s0),
            s0 == state & 63,
            dfa_state(st & 63),
            blocks@.len() * BLOCK + tail@.len() == bytes@.len(),
            blocks@.len() == (bytes@.len() as int) / (BLOCK as int),
            forall|i: int, j: int|
                0 <= i < blocks@.len() && 0 <= j < BLOCK ==> #[trigger] blocks@[i]@[j] == bytes@[i * BLOCK + j],
            forall|j: int| 0 <= j < tail@.len() ==> #[trigger] tail@[j] == bytes@[blocks@.len() * BLOCK + j],
            st & 63 == dfa(s0, bytes@.subrange(0, k * BLOCK)),
    {
        let block = &blocks[k];
        proof {
            lemma_chunk(bytes@, blocks@, k as int);
        }
        if !skip(st, block) {
            st = feed(st, block);
            proof {
                lemma_dfa_concat(s0, bytes@.subrange(0, k * BLOCK), block@);
                assert(bytes@.subrange(0, k * BLOCK) + block@ =~= bytes@.subrange(0, (k + 1) * BLOCK));
            }
            if st & 63 == ERROR {
                proof {
                    lemma_dfa_concat(s0, bytes@.subrange(0, (k + 1) * BLOCK), bytes@.subrange((k + 1) * BLOCK, bytes@.len() as int));
                    assert(bytes@.subrange(0, (k + 1) * BLOCK) + bytes@.subrange((k + 1) * BLOCK, bytes@.len() as int) =~= bytes@);
                    lemma_dfa_error(bytes@.subrange((k + 1) * BLOCK, bytes@.len() as int));
                    assert(ERROR & 63 == ERROR) by (bit_vector);
                }
                return ERROR;
            }
        } else {
            proof {
                lemma_dfa_concat(s0, bytes@.subrange(0, k * BLOCK), block@);
                assert(bytes@.subrange(0, k * BLOCK) + block@ =~= bytes@.subrange(0, (k + 1) * BLOCK));
            }
        }
        proof {
            lemma_dfa_state(s0, bytes@.subrange(0, (k + 1) * BLOCK));
        }
    }
    proof {
        assert(tail@ =~= bytes@.subrange(blocks@.len() * BLOCK, bytes@.len() as int));
        lemma_dfa_concat(s0, bytes@.subrange(0, blocks@.len() * BLOCK), tail@);
        assert(bytes@.subrange(0, blocks@.len() * BLOCK) + tail@ =~= bytes@);
    }
    if tail_ascii(tail) && st & 63 == ACCEPT {
        proof {
            assert(ACCEPT & 63 == ACCEPT) by (bit_vector);
        }
        return ACCEPT;
    }
    feed(st, tail)
}

/// Whether `bytes` is valid UTF-8 (RFC 3629), the accept/reject decision of
/// [`validate`](super::validate) without the error. It accepts exactly
/// the byte strings [`validate_classifying`](super::validate_classifying)
/// accepts.
///
/// Safe Rust, no SIMD (design 9): the shift DFA above, at about one byte
/// per cycle per stream. Two streams, over the two halves of `bytes`, run
/// in lockstep, so their steps overlap. The halves split at a non-continuation
/// byte at most 3 bytes before the middle: on valid text that is a character
/// boundary, so each half is valid exactly when the whole is (if the split
/// is not a boundary, the first half ends inside a character or the second
/// starts with a bad byte, and the whole is invalid too).
pub fn is_valid(bytes: &[u8]) -> (r: bool)
    ensures
        r == valid_utf8(bytes@),
{
    proof {
        lemma_dfa_valid(bytes@);
        assert(ACCEPT & 63 == ACCEPT) by (bit_vector);
    }
    if bytes.len() < 2 * BLOCK {
        return run(ACCEPT, bytes) & 63 == ACCEPT;
    }
    let mut mid = bytes.len() / 2;
    // (A `for _ in 0..3` loop with a `match` guard.)
    let ghost m0 = mid;
    let mut steps: usize = 0;
    while steps < 3
        invariant
            mid < bytes@.len(),
            steps <= 3,
            mid + steps == m0,
            forall|t: int| mid < t <= m0 ==> is_continuation_byte(#[trigger] bytes@[t]),
        ensures
            mid < bytes@.len(),
            mid + 3 >= m0,
            forall|t: int| mid < t <= m0 ==> is_continuation_byte(#[trigger] bytes@[t]),
            mid == 0 || !is_continuation_byte(bytes@[mid as int]) || m0 - mid == 3,
        decreases 3 - steps,
    {
        match bytes.get(mid) {
            Some(&b) if mid > 0 && is_continuation(b) => mid -= 1,
            _ => break,
        }
        steps += 1;
    }
    proof {
        lemma_split_point(bytes@, mid as int, m0 as int);
    }
    let (a, b) = match bytes.split_at_checked(mid) {
        Some(p) => p,
        None => (bytes, &bytes[bytes.len()..]),
    };
    // a.len() <= b.len() (the split is at or before the middle), so `b`
    // has a block for each of `a`'s.
    let (a_blocks, a_rest) = a.as_chunks::<BLOCK>();
    let n = a_blocks.len() * BLOCK;
    let Some((b_lock, b_rest)) = b.split_at_checked(n) else {
        return run(ACCEPT, bytes) & 63 == ACCEPT;
    };
    let b_blocks = b_lock.as_chunks::<BLOCK>().0;
    let (mut sa, mut sb) = (ACCEPT, ACCEPT);
    // (A `for (ca, cb) in a_blocks.iter().zip(b_blocks)` loop.)
    let lanes = if a_blocks.len() < b_blocks.len() {
        a_blocks.len()
    } else {
        b_blocks.len()
    };
    for k in 0..lanes
        invariant
            lanes <= a_blocks@.len(),
            lanes <= b_blocks@.len(),
            a@ == bytes@.subrange(0, mid as int),
            b@ == bytes@.subrange(mid as int, bytes@.len() as int),
            a_blocks@.len() * BLOCK + a_rest@.len() == a@.len(),
            n == a_blocks@.len() * BLOCK,
            b_lock@ == b@.subrange(0, n as int),
            n <= b@.len(),
            b_rest@ == b@.subrange(n as int, b@.len() as int),
            b_blocks@.len() * BLOCK <= b_lock@.len(),
            forall|i: int, j: int|
                0 <= i < a_blocks@.len() && 0 <= j < BLOCK ==> #[trigger] a_blocks@[i]@[j] == a@[i * BLOCK + j],
            forall|j: int| 0 <= j < a_rest@.len() ==> #[trigger] a_rest@[j] == a@[a_blocks@.len() * BLOCK + j],
            forall|i: int, j: int|
                0 <= i < b_blocks@.len() && 0 <= j < BLOCK ==> #[trigger] b_blocks@[i]@[j] == b_lock@[i * BLOCK + j],
            dfa_state(sa & 63),
            dfa_state(sb & 63),
            sa & 63 == dfa(ACCEPT, a@.subrange(0, k * BLOCK)),
            sb & 63 == dfa(ACCEPT, b@.subrange(0, k * BLOCK)),
            valid_utf8(bytes@) ==> dfa(ACCEPT, a@) == ACCEPT && dfa(ACCEPT, b@) == ACCEPT,
            valid_utf8(bytes@) <== dfa(ACCEPT, a@) == ACCEPT && dfa(ACCEPT, b@) == ACCEPT,
    {
        let ca = &a_blocks[k];
        let cb = &b_blocks[k];
        proof {
            assert((k + 1) * BLOCK <= n) by (nonlinear_arith)
                requires
                    k + 1 <= a_blocks@.len(),
                    n == a_blocks@.len() * BLOCK,
            ;
            lemma_chunk(a@, a_blocks@, k as int);
            lemma_chunk(b_lock@, b_blocks@, k as int);
            assert(b_lock@.subrange(k * BLOCK, (k + 1) * BLOCK) =~= b@.subrange(k * BLOCK, (k + 1) * BLOCK));
            lemma_dfa_concat(ACCEPT, a@.subrange(0, k * BLOCK), ca@);
            lemma_dfa_concat(ACCEPT, b@.subrange(0, k * BLOCK), cb@);
            assert(a@.subrange(0, k * BLOCK) + ca@ =~= a@.subrange(0, (k + 1) * BLOCK));
            assert(b@.subrange(0, k * BLOCK) + cb@ =~= b@.subrange(0, (k + 1) * BLOCK));
        }
        match (skip(sa, ca), skip(sb, cb)) {
            (true, true) => {}
            (true, false) => sb = feed(sb, cb),
            (false, true) => sa = feed(sa, ca),
            (false, false) => {
                // Interleaved: the two dependency chains overlap.
                let ghost a0 = sa & 63;
                let ghost b0 = sb & 63;
                for j in 0..BLOCK
                    invariant
                        ca@.len() == BLOCK,
                        cb@.len() == BLOCK,
                        dfa_state(a0),
                        dfa_state(b0),
                        sa & 63 == dfa(a0, ca@.subrange(0, j as int)),
                        sb & 63 == dfa(b0, cb@.subrange(0, j as int)),
                {
                    proof {
                        lemma_dfa_state(a0, ca@.subrange(0, j as int));
                        lemma_dfa_state(b0, cb@.subrange(0, j as int));
                    }
                    sa = dfa_step(sa, ca[j]);
                    sb = dfa_step(sb, cb[j]);
                    proof {
                        assert(ca@.subrange(0, j + 1).drop_last() =~= ca@.subrange(0, j as int));
                        assert(cb@.subrange(0, j + 1).drop_last() =~= cb@.subrange(0, j as int));
                    }
                }
                proof {
                    assert(ca@.subrange(0, BLOCK as int) =~= ca@);
                    assert(cb@.subrange(0, BLOCK as int) =~= cb@);
                }
            }
        }
        proof {
            lemma_dfa_state(ACCEPT, a@.subrange(0, (k + 1) * BLOCK));
            lemma_dfa_state(ACCEPT, b@.subrange(0, (k + 1) * BLOCK));
        }
        if sa & 63 == ERROR || sb & 63 == ERROR {
            proof {
                if valid_utf8(bytes@) {
                    lemma_dfa_prefix_error(a@, (k + 1) * BLOCK);
                    lemma_dfa_prefix_error(b@, (k + 1) * BLOCK);
                }
            }
            return false;
        }
    }
    proof {
        // zip ends with the shorter, `a_blocks`: `b_lock` has `n` bytes.
        vstd::arithmetic::div_mod::lemma_div_by_multiple(a_blocks@.len() as int, BLOCK as int);
        assert(lanes * BLOCK == n);
        assert(a@.subrange(0, n as int) + a_rest@ =~= a@);
        assert(b@.subrange(0, n as int) + b_rest@ =~= b@);
        lemma_dfa_concat(ACCEPT, a@.subrange(0, n as int), a_rest@);
        lemma_dfa_concat(ACCEPT, b@.subrange(0, n as int), b_rest@);
    }
    run(sa, a_rest) & 63 == ACCEPT && run(sb, b_rest) & 63 == ACCEPT
}

// ---- The DFA accepts exactly valid UTF-8 ----

/// Every state the DFA reaches is a state.
proof fn lemma_dfa_state(s: u64, x: Seq<u8>)
    requires
        dfa_state(s),
    ensures
        dfa_state(dfa(s, x)),
    decreases x.len(),
{
    if x.len() > 0 {
        lemma_dfa_state(s, x.drop_last());
    }
}

/// A run over `a + b` is a run over `a`, then over `b`.
proof fn lemma_dfa_concat(s: u64, a: Seq<u8>, b: Seq<u8>)
    ensures
        dfa(s, a + b) == dfa(dfa(s, a), b),
    decreases b.len(),
{
    if b.len() == 0 {
        assert(a + b =~= a);
    } else {
        assert((a + b).drop_last() =~= a + b.drop_last());
        lemma_dfa_concat(s, a, b.drop_last());
    }
}

/// `ERROR` leads only to itself.
proof fn lemma_dfa_error(x: Seq<u8>)
    ensures
        dfa(ERROR, x) == ERROR,
    decreases x.len(),
{
    if x.len() > 0 {
        lemma_dfa_error(x.drop_last());
    }
}

/// ASCII from `ACCEPT` stays at `ACCEPT`.
proof fn lemma_dfa_ascii(x: Seq<u8>)
    requires
        forall|t: int| 0 <= t < x.len() ==> #[trigger] x[t] < 0x80,
    ensures
        dfa(ACCEPT, x) == ACCEPT,
    decreases x.len(),
{
    if x.len() > 0 {
        lemma_dfa_ascii(x.drop_last());
    }
}

/// The first step of a run.
proof fn lemma_dfa_front(s: u64, x: Seq<u8>)
    requires
        x.len() > 0,
    ensures
        dfa(s, x) == dfa(dstep(s, x[0]), x.drop_first()),
{
    lemma_dfa_concat(s, seq![x[0]], x.drop_first());
    assert(seq![x[0]] + x.drop_first() =~= x);
    assert(seq![x[0]].drop_last() =~= Seq::<u8>::empty());
    assert(dfa(s, Seq::<u8>::empty()) == s);
    assert(dfa(s, seq![x[0]]) == dstep(dfa(s, seq![x[0]].drop_last()), x[0]));
}

/// What the rest of the bytes must be for a run from `s` to end at
/// `ACCEPT`: valid UTF-8 from `ACCEPT`, nothing from `ERROR`, and from a
/// state inside a character, a byte that state takes, then what the next
/// state needs.
spec fn good(s: u64, x: Seq<u8>) -> bool
    decreases x.len(),
{
    if s == ACCEPT {
        valid_utf8(x)
    } else if s == ERROR {
        false
    } else {
        x.len() > 0 && good(dstep(s, x[0]), x.drop_first())
    }
}

/// A run from a state ends at `ACCEPT` exactly when the bytes are what
/// the state needs ([`good`]).
proof fn lemma_dfa_good(s: u64, x: Seq<u8>)
    requires
        dfa_state(s),
    ensures
        (dfa(s, x) == ACCEPT) == good(s, x),
    decreases x.len(),
{
    if x.len() == 0 {
        assert(valid_utf8(x));
    } else {
        lemma_dfa_front(s, x);
        let t = dstep(s, x[0]);
        lemma_dfa_good(t, x.drop_first());
        if s == ERROR {
            lemma_dfa_error(x.drop_first());
        } else if s == ACCEPT {
            lemma_first_char(x);
        }
    }
}

/// From `ACCEPT`, the bytes are valid UTF-8 exactly when the first
/// character is well-formed by RFC 3629's table and the rest is valid.
proof fn lemma_first_char(x: Seq<u8>)
    requires
        x.len() > 0,
    ensures
        valid_utf8(x) == good(dstep(ACCEPT, x[0]), x.drop_first()),
{
    let c = x[0];
    if c <= 0x7f {
        assert(valid_first_scalar(x));
        assert(pop_first_scalar(x) =~= x.drop_first());
    } else if c < 0xc0 || c > 0xf7 {
        assert(!valid_first_scalar(x));
    } else if c <= 0xdf {
        lemma_first_w2(x);
    } else if c <= 0xef {
        lemma_first_w3(x);
    } else {
        lemma_first_w4(x);
    }
}

/// [`lemma_first_char`] for a lead byte `C0..=DF`.
proof fn lemma_first_w2(x: Seq<u8>)
    requires
        x.len() > 0,
        0xc0 <= x[0] <= 0xdf,
    ensures
        valid_utf8(x) == good(dstep(ACCEPT, x[0]), x.drop_first()),
{
    reveal_with_fuel(good, 2);
    let c = x[0];
    let n = x.len() as int;
    let r1 = x.drop_first();
    assert(c & 0x3e != 0 <==> c >= 0xc2) by (bit_vector)
        requires
            0xc0 <= c <= 0xdf,
    ;
    if n >= 2 && is_continuation_byte(x[1]) {
        lemma_form(x, 1);
        assert(r1[0] == x[1]);
        assert(r1.drop_first() =~= x.subrange(2, n));
        if valid_first_scalar(x) {
            assert(pop_first_scalar(x) =~= x.subrange(2, n));
        }
    } else {
        assert(!valid_first_scalar(x));
        if n >= 2 {
            assert(r1[0] == x[1]);
        }
    }
}

/// [`lemma_first_char`] for a lead byte `E0..=EF`.
proof fn lemma_first_w3(x: Seq<u8>)
    requires
        x.len() > 0,
        0xe0 <= x[0] <= 0xef,
    ensures
        valid_utf8(x) == good(dstep(ACCEPT, x[0]), x.drop_first()),
{
    reveal_with_fuel(good, 3);
    let c = x[0];
    let n = x.len() as int;
    let r1 = x.drop_first();
    let r2 = r1.drop_first();
    if n >= 2 {
        assert(r1[0] == x[1]);
    }
    if n >= 3 {
        assert(r2[0] == x[2]);
    }
    if n >= 3 && is_continuation_byte(x[1]) && is_continuation_byte(x[2]) {
        lemma_form(x, 2);
        let d = x[1];
        assert(c == 0xe0 && d & 0x20 == 0 <==> c == 0xe0 && d < 0xa0) by (bit_vector)
            requires
                0x80 <= d <= 0xbf,
        ;
        assert(r2.drop_first() =~= x.subrange(3, n));
        if valid_first_scalar(x) {
            assert(pop_first_scalar(x) =~= x.subrange(3, n));
        }
    } else {
        assert(!valid_first_scalar(x));
    }
}

/// [`lemma_first_char`] for a lead byte `F0..=F7`.
proof fn lemma_first_w4(x: Seq<u8>)
    requires
        x.len() > 0,
        0xf0 <= x[0] <= 0xf7,
    ensures
        valid_utf8(x) == good(dstep(ACCEPT, x[0]), x.drop_first()),
{
    reveal_with_fuel(good, 4);
    let c = x[0];
    let n = x.len() as int;
    let r1 = x.drop_first();
    let r2 = r1.drop_first();
    let r3 = r2.drop_first();
    if n >= 2 {
        assert(r1[0] == x[1]);
    }
    if n >= 3 {
        assert(r2[0] == x[2]);
    }
    if n >= 4 {
        assert(r3[0] == x[3]);
    }
    if n >= 4 && is_continuation_byte(x[1]) && is_continuation_byte(x[2]) && is_continuation_byte(x[3]) {
        lemma_form(x, 3);
        assert(r3.drop_first() =~= x.subrange(4, n));
        if valid_first_scalar(x) {
            assert(pop_first_scalar(x) =~= x.subrange(4, n));
        }
    } else {
        assert(!valid_first_scalar(x));
    }
}

/// The DFA from `ACCEPT` accepts exactly valid UTF-8.
proof fn lemma_dfa_valid(x: Seq<u8>)
    ensures
        (dfa(ACCEPT, x) == ACCEPT) == valid_utf8(x),
{
    lemma_dfa_good(ACCEPT, x);
}

/// The `k`th block of `as_chunks` is the bytes at `k * BLOCK` on.
proof fn lemma_chunk(s: Seq<u8>, blocks: Seq<[u8; BLOCK]>, k: int)
    requires
        0 <= k < blocks.len(),
        blocks.len() * BLOCK <= s.len(),
        forall|i: int, j: int| 0 <= i < blocks.len() && 0 <= j < BLOCK ==> #[trigger] blocks[i]@[j] == s[i * BLOCK + j],
    ensures
        (k + 1) * BLOCK <= s.len(),
        blocks[k]@ =~= s.subrange(k * BLOCK, (k + 1) * BLOCK),
{
    assert((k + 1) * BLOCK <= blocks.len() * BLOCK) by (nonlinear_arith)
        requires
            k + 1 <= blocks.len(),
    ;
    assert forall|j: int| 0 <= j < BLOCK implies blocks[k]@[j] == s.subrange(k * BLOCK, (k + 1) * BLOCK)[j] by {
        assert(blocks[k]@[j] == s[k * BLOCK + j]);
    }
}

/// A prefix of a string the DFA accepts never reaches `ERROR`.
proof fn lemma_dfa_prefix_error(x: Seq<u8>, m: int)
    requires
        0 <= m <= x.len(),
        dfa(ACCEPT, x) == ACCEPT,
    ensures
        dfa(ACCEPT, x.subrange(0, m)) != ERROR,
{
    lemma_dfa_concat(ACCEPT, x.subrange(0, m), x.subrange(m, x.len() as int));
    assert(x.subrange(0, m) + x.subrange(m, x.len() as int) =~= x);
    if dfa(ACCEPT, x.subrange(0, m)) == ERROR {
        lemma_dfa_error(x.subrange(m, x.len() as int));
    }
}

/// From a state inside a character a byte that is not a continuation
/// byte leads to `ERROR`; from `ACCEPT` a continuation byte does.
proof fn lemma_dstep_boundary(s: u64, b: u8)
    requires
        dfa_state(s),
    ensures
        s != ACCEPT && !is_continuation_byte(b) ==> dstep(s, b) == ERROR,
        s == ACCEPT && is_continuation_byte(b) ==> dstep(s, b) == ERROR,
{
}

/// Where [`is_valid`] splits: at `mid`, after stepping back over at most
/// three continuation bytes from `m0`. The whole is valid exactly when
/// both halves are.
proof fn lemma_split_point(s: Seq<u8>, mid: int, m0: int)
    requires
        0 <= mid <= m0 < s.len(),
        m0 - mid <= 3,
        forall|t: int| mid < t <= m0 ==> is_continuation_byte(#[trigger] s[t]),
        // The loop stopped: at 0, at a byte that is not a continuation
        // byte, or after three steps back.
        mid == 0 || !is_continuation_byte(s[mid]) || m0 - mid == 3,
    ensures
        valid_utf8(s) ==> dfa(ACCEPT, s.subrange(0, mid)) == ACCEPT
            && dfa(ACCEPT, s.subrange(mid, s.len() as int)) == ACCEPT,
        valid_utf8(s) <== dfa(ACCEPT, s.subrange(0, mid)) == ACCEPT
            && dfa(ACCEPT, s.subrange(mid, s.len() as int)) == ACCEPT,
{
    let a = s.subrange(0, mid);
    let b = s.subrange(mid, s.len() as int);
    assert(a + b =~= s);
    lemma_dfa_concat(ACCEPT, a, b);
    lemma_dfa_valid(s);
    lemma_dfa_valid(a);
    lemma_dfa_valid(b);
    lemma_dfa_state(ACCEPT, a);
    let sa = dfa(ACCEPT, a);
    if valid_utf8(s) && sa != ACCEPT {
        // `b` starts with `s[mid]`.
        lemma_dfa_front(sa, b);
        lemma_dstep_boundary(sa, b[0]);
        if mid == 0 {
            assert(a.len() == 0);
        } else if !is_continuation_byte(s[mid]) {
            lemma_dfa_error(b.drop_first());
        } else {
            // Four continuation bytes in a row, `s[mid..=mid + 3]`: no
            // state takes them all.
            lemma_four_conts(s, mid);
        }
    }
}

/// Valid UTF-8 has no four continuation bytes in a row.
proof fn lemma_four_conts(s: Seq<u8>, i: int)
    requires
        0 <= i,
        i + 3 < s.len(),
        forall|t: int| i <= t <= i + 3 ==> is_continuation_byte(#[trigger] s[t]),
    ensures
        dfa(ACCEPT, s) != ACCEPT,
{
    let p = s.subrange(0, i);
    let q = s.subrange(i, i + 4);
    let z = s.subrange(i + 4, s.len() as int);
    assert(p + q + z =~= s);
    lemma_dfa_concat(ACCEPT, p + q, z);
    lemma_dfa_concat(ACCEPT, p, q);
    lemma_dfa_state(ACCEPT, p);
    let st = dfa(ACCEPT, p);
    assert(q.drop_last().drop_last().drop_last().drop_last() =~= Seq::<u8>::empty());
    assert(q.drop_last().drop_last().drop_last() =~= seq![q[0]]);
    assert(q.drop_last().drop_last() =~= seq![q[0], q[1]]);
    assert(q.drop_last() =~= seq![q[0], q[1], q[2]]);
    reveal_with_fuel(dfa, 5);
    assert(dfa(st, q) == ERROR);
    lemma_dfa_error(z);
}

} // verus!

#[cfg(test)]
mod tests {
    use super::*;

    /// The table [`dfa_step`] reads holds [`dstep_exec`] (and so the spec
    /// `dstep`) at every state's bits, for every byte (SEAMS.md S-vu10).
    #[test]
    fn table_is_dstep() {
        let states = [
            ERROR, ACCEPT, CONT1, CONT2, CONT3, AFTER_E0, AFTER_ED, AFTER_F0, AFTER_F4,
        ];
        for b in 0..=u8::MAX {
            for &s in &states {
                // The bits above the state's are the rest of a row: any.
                for high in [0, 1 << 6, u64::MAX << 6] {
                    assert_eq!(
                        dfa_step(s | high, b) & 63,
                        dstep_exec(s, b),
                        "byte {b:#04x}, state {s}"
                    );
                }
            }
        }
    }
}

// Kani harnesses for this file's seams (`make kani`); never part of a
// build.
#[cfg(kani)]
#[path = "../kani/utf.rs"]
mod kani_proofs;
