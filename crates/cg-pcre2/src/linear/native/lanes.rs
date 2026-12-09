//! The vector scan's lane functions (part of S-jit-2's model, the meaning
//! the simulation gives each NEON form and bit count the encoder emits),
//! as specs and as computed functions proved equal to them.
//! `tests::words_answer_as_the_program` runs the encoder's vector runs on
//! them, and the C API's co-simulation test (`exec::cosim_tests`) runs
//! each form on the hardware over random lanes and compares it with the
//! computed function, which is how the model's reading of the
//! instructions is checked.

// Lane values are bytes, and shifts and indexes stay below 64.
#![allow(clippy::cast_possible_truncation)]

use vstd::prelude::*;

verus! {

/// The largest of the first `n` lanes of `s` (`umaxv`).
pub open spec fn umax(s: Seq<u8>, n: int) -> u8
    decreases n,
{
    if n <= 0 {
        0
    } else {
        let a = umax(s, n - 1);
        if s[n - 1] > a {
            s[n - 1]
        } else {
            a
        }
    }
}

/// `shrn`'s lane `j`: lanes `2j` and `2j + 1` of `s` as one 16-bit lane
/// (little-endian), shifted right 4, its low 8 bits.
pub open spec fn shrn_lane(s: Seq<u8>, j: int) -> u8 {
    ((((s[2 * j] as u16) | ((s[2 * j + 1] as u16) << 8u16)) >> 4u16) & 0xFFu16) as u8
}

/// `sub vD.16b, vN.16b, vM.16b`: `a - b` lane-wise, modulo 256.
pub open spec fn sub_lanes(a: Seq<u8>, b: Seq<u8>) -> Seq<u8> {
    Seq::new(16, |j: int| ((a[j] - b[j]) % 256) as u8)
}

/// `cmhs vD.16b, vN.16b, vM.16b`: all ones where `x >= y` (unsigned).
pub open spec fn cmhs_lanes(x: Seq<u8>, y: Seq<u8>) -> Seq<u8> {
    Seq::new(
        16,
        |j: int|
            if x[j] >= y[j] {
                0xFFu8
            } else {
                0u8
            },
    )
}

/// `cmhi vD.16b, vN.16b, vM.16b`: all ones where `x > y` (unsigned).
pub open spec fn cmhi_lanes(x: Seq<u8>, y: Seq<u8>) -> Seq<u8> {
    Seq::new(
        16,
        |j: int|
            if x[j] > y[j] {
                0xFFu8
            } else {
                0u8
            },
    )
}

/// `orr vD.16b, vN.16b, vM.16b`.
pub open spec fn orr_lanes(a: Seq<u8>, b: Seq<u8>) -> Seq<u8> {
    Seq::new(16, |j: int| a[j] | b[j])
}

/// `and vD.16b, vN.16b, vM.16b`.
pub open spec fn and_lanes(a: Seq<u8>, b: Seq<u8>) -> Seq<u8> {
    Seq::new(16, |j: int| a[j] & b[j])
}

/// `umaxv bD, vN.16b`: lane 0 the largest lane, the rest of the register
/// zero.
pub open spec fn umaxv_lanes(s: Seq<u8>) -> Seq<u8> {
    Seq::new(
        16,
        |j: int|
            if j == 0 {
                umax(s, 16)
            } else {
                0u8
            },
    )
}

/// `shrn vD.8b, vN.8h, #4`: lanes 0 to 7 [`shrn_lane`], the rest of the
/// register zero.
pub open spec fn shrn_lanes(s: Seq<u8>) -> Seq<u8> {
    Seq::new(
        16,
        |j: int|
            if j < 8 {
                shrn_lane(s, j)
            } else {
                0u8
            },
    )
}

/// `fmov wD, sN`: the first 4 lanes, little-endian.
pub open spec fn lew(s: Seq<u8>) -> int {
    s[0] + 0x100 * s[1] + 0x1_0000 * s[2] + 0x100_0000 * s[3]
}

/// `fmov xD, dN`: the first 8 lanes, little-endian.
pub open spec fn le64(s: Seq<u8>) -> u64 {
    (s[0] as u64) | ((s[1] as u64) << 8u64) | ((s[2] as u64) << 16u64) | ((s[3] as u64) << 24u64) | ((s[4] as u64) << 32u64) | ((
    s[5] as u64) << 40u64) | ((s[6] as u64) << 48u64) | ((s[7] as u64) << 56u64)
}

/// Bit `i` of `x`, 0 or 1.
pub open spec fn bit64(x: u64, i: int) -> u64 {
    (x >> (i as u64)) & 1u64
}

/// `x`'s low `n` bits reversed into the top `n` (bit `i` to bit `63 - i`).
pub open spec fn rbit_n(x: u64, n: nat) -> u64
    decreases n,
{
    if n == 0 || n > 64 {
        0
    } else {
        rbit_n(x, (n - 1) as nat) | (bit64(x, n - 1) << ((64 - n) as u64))
    }
}

/// `rbit`: `x`'s 64 bits reversed.
pub open spec fn rbit64(x: u64) -> u64 {
    rbit_n(x, 64)
}

/// Bit `63 - i` of `y`: its `i`th bit from the top.
pub open spec fn tbit(y: u64, i: int) -> u64 {
    bit64(y, 63 - i)
}

/// The leading zeros of `y` from bit `63 - k` down.
pub open spec fn clz_from(y: u64, k: nat) -> nat
    decreases 64 - k,
{
    if k >= 64 {
        64
    } else if tbit(y, k as int) == 1 {
        k
    } else {
        clz_from(y, k + 1)
    }
}

/// `clz`: `y`'s leading zeros (64 for 0).
pub open spec fn clz64(y: u64) -> nat {
    clz_from(y, 0)
}

/// [`sub_lanes`], computed.
pub fn sub16(a: &[u8], b: &[u8]) -> (r: Vec<u8>)
    requires
        a@.len() == 16,
        b@.len() == 16,
    ensures
        r@ == sub_lanes(a@, b@),
{
    let mut r: Vec<u8> = Vec::new();
    let mut j: usize = 0;
    while j < 16
        invariant
            j <= 16,
            a@.len() == 16,
            b@.len() == 16,
            r@.len() == j,
            forall|i: int| 0 <= i < j ==> #[trigger] r@[i] == sub_lanes(a@, b@)[i],
        decreases 16 - j,
    {
        let d = ((a[j] as u32 + 256 - b[j] as u32) % 256) as u8;
        assert(d == ((a@[j as int] - b@[j as int]) % 256) as u8) by {
            if a@[j as int] >= b@[j as int] {
                assert((a@[j as int] as int + 256 - b@[j as int] as int) % 256 == a@[j as int] - b@[j as int]);
            } else {
                assert((a@[j as int] - b@[j as int]) % 256 == a@[j as int] as int + 256 - b@[j as int] as int);
            }
        }
        r.push(d);
        j += 1;
    }
    assert(r@ =~= sub_lanes(a@, b@));
    r
}

/// [`cmhs_lanes`] (`hi` false) or [`cmhi_lanes`] (`hi` true), computed.
pub fn cmh16(x: &[u8], y: &[u8], hi: bool) -> (r: Vec<u8>)
    requires
        x@.len() == 16,
        y@.len() == 16,
    ensures
        r@ == if hi {
            cmhi_lanes(x@, y@)
        } else {
            cmhs_lanes(x@, y@)
        },
{
    let ghost want = if hi {
        cmhi_lanes(x@, y@)
    } else {
        cmhs_lanes(x@, y@)
    };
    let mut r: Vec<u8> = Vec::new();
    let mut j: usize = 0;
    while j < 16
        invariant
            j <= 16,
            x@.len() == 16,
            y@.len() == 16,
            want == if hi {
                cmhi_lanes(x@, y@)
            } else {
                cmhs_lanes(x@, y@)
            },
            r@.len() == j,
            forall|i: int| 0 <= i < j ==> #[trigger] r@[i] == want[i],
        decreases 16 - j,
    {
        let t = if hi {
            x[j] > y[j]
        } else {
            x[j] >= y[j]
        };
        r.push(
            if t {
                0xFF
            } else {
                0
            },
        );
        j += 1;
    }
    assert(r@ =~= want);
    r
}

/// [`orr_lanes`] (`and` false) or [`and_lanes`] (`and` true), computed.
pub fn logic16(a: &[u8], b: &[u8], and: bool) -> (r: Vec<u8>)
    requires
        a@.len() == 16,
        b@.len() == 16,
    ensures
        r@ == if and {
            and_lanes(a@, b@)
        } else {
            orr_lanes(a@, b@)
        },
{
    let ghost want = if and {
        and_lanes(a@, b@)
    } else {
        orr_lanes(a@, b@)
    };
    let mut r: Vec<u8> = Vec::new();
    let mut j: usize = 0;
    while j < 16
        invariant
            j <= 16,
            a@.len() == 16,
            b@.len() == 16,
            want == if and {
                and_lanes(a@, b@)
            } else {
                orr_lanes(a@, b@)
            },
            r@.len() == j,
            forall|i: int| 0 <= i < j ==> #[trigger] r@[i] == want[i],
        decreases 16 - j,
    {
        r.push(
            if and {
                a[j] & b[j]
            } else {
                a[j] | b[j]
            },
        );
        j += 1;
    }
    assert(r@ =~= want);
    r
}

/// [`umaxv_lanes`], computed.
pub fn umaxv16(s: &[u8]) -> (r: Vec<u8>)
    requires
        s@.len() == 16,
    ensures
        r@ == umaxv_lanes(s@),
{
    let mut m: u8 = 0;
    let mut j: usize = 0;
    while j < 16
        invariant
            j <= 16,
            s@.len() == 16,
            m == umax(s@, j as int),
        decreases 16 - j,
    {
        if s[j] > m {
            m = s[j];
        }
        j += 1;
    }
    let mut r: Vec<u8> = Vec::new();
    r.push(m);
    let mut j: usize = 1;
    while j < 16
        invariant
            1 <= j <= 16,
            r@.len() == j,
            r@[0] == umax(s@, 16),
            forall|i: int| 1 <= i < j ==> #[trigger] r@[i] == 0,
        decreases 16 - j,
    {
        r.push(0);
        j += 1;
    }
    assert(r@ =~= umaxv_lanes(s@));
    r
}

/// [`shrn_lanes`], computed.
pub fn shrn16(s: &[u8]) -> (r: Vec<u8>)
    requires
        s@.len() == 16,
    ensures
        r@ == shrn_lanes(s@),
{
    let mut r: Vec<u8> = Vec::new();
    let mut j: usize = 0;
    while j < 16
        invariant
            j <= 16,
            s@.len() == 16,
            r@.len() == j,
            forall|i: int| 0 <= i < j ==> #[trigger] r@[i] == shrn_lanes(s@)[i],
        decreases 16 - j,
    {
        r.push(
            if j < 8 {
                ((((s[2 * j] as u16) | ((s[2 * j + 1] as u16) << 8u16)) >> 4u16) & 0xFFu16) as u8
            } else {
                0
            },
        );
        j += 1;
    }
    assert(r@ =~= shrn_lanes(s@));
    r
}

/// [`lew`], computed.
pub fn lew16(s: &[u8]) -> (r: u32)
    requires
        s@.len() == 16,
    ensures
        r as int == lew(s@),
{
    s[0] as u32 + 0x100 * s[1] as u32 + 0x1_0000 * s[2] as u32 + 0x100_0000 * s[3] as u32
}

/// [`le64`], computed.
pub fn le64_16(s: &[u8]) -> (r: u64)
    requires
        s@.len() == 16,
    ensures
        r == le64(s@),
{
    (s[0] as u64) | ((s[1] as u64) << 8u64) | ((s[2] as u64) << 16u64) | ((s[3] as u64) << 24u64) | ((s[4] as u64) << 32u64) | ((
    s[5] as u64) << 40u64) | ((s[6] as u64) << 48u64) | ((s[7] as u64) << 56u64)
}

/// [`rbit64`], computed.
pub fn rbit(x: u64) -> (r: u64)
    ensures
        r == rbit64(x),
{
    let mut r: u64 = 0;
    let mut n: u64 = 0;
    while n < 64
        invariant
            n <= 64,
            r == rbit_n(x, n as nat),
        decreases 64 - n,
    {
        r |= ((x >> n) & 1) << (63 - n);
        n += 1;
    }
    r
}

/// [`clz64`], computed.
pub fn clz(y: u64) -> (r: u32)
    ensures
        r as nat == clz64(y),
{
    let mut k: u64 = 0;
    while k < 64
        invariant
            k <= 64,
            clz_from(y, k as nat) == clz_from(y, 0),
        decreases 64 - k,
    {
        if (y >> (63 - k)) & 1 == 1 {
            return k as u32;
        }
        k += 1;
    }
    64
}

} // verus!
