//! The wide caseless backreference (BT-refu-wide, #1825 slice 3,
//! verus/theorems/JIT-UTF-refw.md): a caseless `Backref` in UTF mode whose
//! group text holds characters at or above U+0080.
//!
//! BT-ref-iU's compare (`btsim::refi_bail_insns`) bails at every group
//! unit at or above 0x80, so a caseless backreference over wide text
//! always reruns on the VM. This module holds the parts of its native
//! compare that do not depend on how the code's program states it:
//!
//! - The class of a wide character ([`wclass`]): the character, its other
//!   case and its caseless set (`cg_pcre2_unicode::case`), which is
//!   exactly the set `spec::caseless_eq_spec` admits against it outside
//!   Turkish casing and `CASELESS_RESTRICT` ([`lemma_wclass`]).
//! - A key ([`wkey`]): a scalar at or above U+0080 whose class holds only
//!   such scalars. The compare knows a table of keys, read from the
//!   program's wide items ([`refw_keys_x`]); which keys it knows decides
//!   only where it bails, never what it answers.
//! - The compare's answer ([`refw_walk`]), mode-free: units below 0x80
//!   pair up through the tables' lower-case map as BT-ref-iU's do (and
//!   bail at a subject's unit at or above 0x80 against `K`, `k`, `S` or
//!   `s`, #1440); at a group unit at or above 0x80, the first key whose
//!   encoding is there and ends inside the group's text, then the first
//!   member of its class whose encoding is at the position, each side
//!   moving by its own length (Ⱥ is two units, ⱥ three); no key is a bail,
//!   no member a mismatch.
//! - The bridge ([`lemma_refw_walk`]): where that compare does not bail,
//!   it is UTF mode's walk (`spec::refu_walk(true, ..)`, VS-ref-iU), on
//!   any subject, valid UTF-8 or not: a key's encoding at the cursor
//!   decodes as the key (`spec_lalt::lemma_enc_read`), and a character the
//!   walk reads at the position that is in the class is a scalar whose
//!   encoding is there (`spec_lalt::lemma_read_enc`).

use vstd::prelude::*;

#[cfg(verus_keep_ghost)]
use super::btcert::{
    at_f, fcf, fu, hd, lctx, lemma_at_f_split, lemma_br, lemma_same, lok, refi_loop_f, same, ut_out,
};
#[cfg(verus_keep_ghost)]
use super::btcheck::FOLD;
#[cfg(verus_keep_ghost)]
use super::btcheck::{Facts, Shape, exit_bt, sub};
#[cfg(verus_keep_ghost)]
use super::btref::{kept_ref, lemma_s_addimm, lemma_s_ldrb};
#[cfg(verus_keep_ghost)]
use super::btrep::lemma_s_subimm;
#[cfg(verus_keep_ghost)]
use super::btrun::{
    lemma_at, lemma_s, lemma_s_add2, lemma_s_b, lemma_s_bc, lemma_s_cmp9, lemma_s_cmp21,
    lemma_s_cmpreg, lemma_then, place, regs_ok,
};
#[cfg(verus_keep_ghost)]
use super::btsim::kkss;
#[cfg(verus_keep_ghost)]
use super::btsim::{
    BMem, Bm, BtLay, b_to, b3_pc, bc, exec_b, fold_apart, refi_cmp_insns, refi_head_insns, rliw,
};
#[cfg(verus_keep_ghost)]
use super::btutf::{lcc_ascii, lemma_eq_ascii};
use super::btvalidate::{BtLayout, b_to_x, bc_x};
use super::check::Cond;
#[cfg(verus_keep_ghost)]
use super::check::{Insn, Mach, m64};
use super::op::{Op, Ops};
#[cfg(verus_keep_ghost)]
use super::sim::{at_code, lemma_at_code_split};
use crate::vm::prog::{Inst, Program};
#[cfg(verus_keep_ghost)]
use crate::vm::spec::{caseless_eq_spec, char_at_spec, literal_spec, lower_unit_spec, refu_walk};
#[cfg(verus_keep_ghost)]
use crate::vm::spec_lalt::{lemma_enc_read, lemma_read_enc};
#[cfg(verus_keep_ghost)]
use crate::vm::unicode::CaseOpts;
#[cfg(verus_keep_ghost)]
use cg_pcre2_unicode::case::{spec_caseless_set, spec_other_case};
#[cfg(verus_keep_ghost)]
use vstd::utf8::{encode_scalar, is_scalar};

verus! {

// ---- The class of a wide character ----

/// The characters a caseless backreference matches against the group's
/// character `d` outside Turkish casing and `CASELESS_RESTRICT`: `d`, its
/// other case and its caseless set (some may repeat).
pub(crate) open spec fn wclass(d: u32) -> Seq<u32> {
    seq![d] + (match spec_other_case(d) {
        Some(o) => seq![o],
        None => Seq::<u32>::empty(),
    }) + (match spec_caseless_set(d) {
        Some(s) => s,
        None => Seq::<u32>::empty(),
    })
}

/// A key of the compare's table: a scalar at or above U+0080 whose class
/// holds only scalars at or above U+0080.
pub(crate) open spec fn wkey(d: u32) -> bool {
    &&& is_scalar(d)
    &&& 0x80 <= d
    &&& forall|j: int| 0 <= j < wclass(d).len() ==> is_scalar(#[trigger] wclass(d)[j]) && 0x80 <= wclass(d)[j]
}

/// [`wclass`] is the set `caseless_eq_spec` admits against `d`, outside
/// Turkish casing and `CASELESS_RESTRICT`.
pub(crate) proof fn lemma_wclass(c: u32, d: u32, opts: CaseOpts)
    requires
        !opts.turkish,
        !opts.restrict,
    ensures
        caseless_eq_spec(c, d, opts) <==> wclass(d).contains(c),
{
    let a: Seq<u32> = seq![d];
    let o: Seq<u32> = match spec_other_case(d) {
        Some(o) => seq![o],
        None => Seq::<u32>::empty(),
    };
    let st: Seq<u32> = match spec_caseless_set(d) {
        Some(s) => s,
        None => Seq::<u32>::empty(),
    };
    let w = wclass(d);
    assert(w =~= a + o + st);
    if caseless_eq_spec(c, d, opts) {
        if c == d {
            assert(w[0] == c);
        } else if spec_other_case(d) == Some(c) {
            assert(w[1] == c);
        } else {
            let s = spec_caseless_set(d)->0;
            let i = choose|i: int| 0 <= i < s.len() && s[i] == c;
            assert(w[1 + o.len() + i] == c);
        }
    }
    if w.contains(c) {
        let i = choose|i: int| 0 <= i < w.len() && w[i] == c;
        if i == 0 {
        } else if i < 1 + o.len() {
            assert(o[0] == c);
        } else {
            assert(st[i - 1 - o.len()] == c);
            assert(st.contains(c));
        }
    }
}

/// The `BackrefWide` at `k` compares under Turkish casing (BT-ref-tk,
/// #2095): the compare's Turkish form ([`refw_walk`]'s `tk`). Its case
/// options are its own `extra`'s (BT-refc, #2201): the program's over a
/// caseless `Backref`, a `BackrefCaseless`'s own over one, where
/// `CASELESS_RESTRICT` turns Turkish casing off
/// (`CaseOpts::spec_from_extra`).
pub(crate) open spec fn tk_of(p: Program<u8>, k: int) -> bool {
    p.insts@[k] matches Inst::BackrefWide { extra, .. } && CaseOpts::spec_from_extra(extra).turkish
}

/// A group unit the Turkish compare sends to its keys: `I` or `i`, whose
/// classes under Turkish casing hold U+0131 and U+0130.
pub(crate) open spec fn tk_unit(tk: bool, u: u8) -> bool {
    tk && (u == 0x49 || u == 0x69)
}

/// The characters a caseless backreference matches against the key `d`
/// under Turkish casing `tk`: `spec::caseless_eq_spec`'s Turkish branch
/// for `I`, `i`, U+0130 and U+0131 (`I` with U+0131, `i` with U+0130),
/// else [`wclass`].
pub(crate) open spec fn kclass(d: u32, tk: bool) -> Seq<u32> {
    if tk && d == 0x49 {
        seq![0x49u32, 0x131u32]
    } else if tk && d == 0x69 {
        seq![0x69u32, 0x130u32]
    } else if tk && d == 0x130 {
        seq![0x130u32, 0x69u32]
    } else if tk && d == 0x131 {
        seq![0x131u32, 0x49u32]
    } else {
        wclass(d)
    }
}

/// A key of the compare's table under Turkish casing `tk`: a [`wkey`], or
/// under `tk` `I` or `i` (the Turkish keys, [`tk_keys`]).
pub(crate) open spec fn ckey(d: u32, tk: bool) -> bool {
    wkey(d) || (tk && (d == 0x49 || d == 0x69))
}

/// The keys the template carries for a table `ks`: under `tk`, `I` and `i`
/// first.
pub(crate) open spec fn tk_keys(ks: Seq<u32>, tk: bool) -> Seq<u32> {
    if tk {
        seq![0x49u32, 0x69u32] + ks
    } else {
        ks
    }
}

/// [`kclass`] is the set `caseless_eq_spec` admits against `d`, Turkish
/// casing or not, outside `CASELESS_RESTRICT`: under Turkish casing only
/// `I`, `i`, U+0130 and U+0131 take its Turkish branch, and the others
/// compare as without it ([`lemma_wclass`]).
pub(crate) proof fn lemma_kclass(c: u32, d: u32, opts: CaseOpts)
    requires
        !opts.restrict || (wkey(d) && !opts.turkish),
    ensures
        caseless_eq_spec(c, d, opts) <==> kclass(d, opts.turkish).contains(c),
{
    if opts.restrict {
        lemma_restrict_wkey(c, d, opts);
        lemma_wclass(c, d, CaseOpts { restrict: false, turkish: false });
        return;
    }
    let k = kclass(d, opts.turkish);
    if opts.turkish && (d == 0x49 || d == 0x69 || d == 0x130 || d == 0x131) {
        assert(k.len() == 2);
        if caseless_eq_spec(c, d, opts) {
            if c == k[0] {
                assert(k[0] == c);
            } else {
                assert(k[1] == c);
            }
        }
        if k.contains(c) {
            let i = choose|i: int| 0 <= i < k.len() && k[i] == c;
            assert(i == 0 || i == 1);
        }
    } else {
        let o2 = CaseOpts { turkish: false, ..opts };
        lemma_wclass(c, d, o2);
        assert(caseless_eq_spec(c, d, opts) == caseless_eq_spec(c, d, o2));
    }
}

/// Against a [`wkey`] `CASELESS_RESTRICT` drops nothing (BT-refc, #2201):
/// it drops a caseless set whose first member is below U+0080, and every
/// member of a key's set is in its class, at or above U+0080.
pub(crate) proof fn lemma_restrict_wkey(c: u32, d: u32, opts: CaseOpts)
    requires
        wkey(d),
        !opts.turkish,
    ensures
        caseless_eq_spec(c, d, opts) == caseless_eq_spec(c, d, CaseOpts { restrict: false, turkish: false }),
{
    if let Some(set) = spec_caseless_set(d) {
        if set.len() > 0 {
            let o: Seq<u32> = match spec_other_case(d) {
                Some(o) => seq![o],
                None => Seq::<u32>::empty(),
            };
            assert(wclass(d) =~= seq![d] + o + set);
            assert(wclass(d)[1 + o.len() as int] == set[0]);
        }
    }
}

/// A key's facts the template reads: a scalar of one to four units, and
/// every member of its class a scalar.
pub(crate) proof fn lemma_ckey(d: u32, tk: bool)
    requires
        ckey(d, tk),
    ensures
        is_scalar(d),
        1 <= encode_scalar(d).len() <= 4,
        forall|m: int| 0 <= m < kclass(d, tk).len() ==> is_scalar(#[trigger] kclass(d, tk)[m]),
{
    if wkey(d) {
        assert forall|m: int| 0 <= m < kclass(d, tk).len() implies is_scalar(#[trigger] kclass(d, tk)[m]) by {
            if !(tk && (d == 0x130 || d == 0x131)) {
                assert(is_scalar(wclass(d)[m]));
            }
        }
    }
    lemma_enc_len(d);
}

// ---- The compare ----

/// The first of the keys `ks[i..]` whose encoding is at `b` of `whole`
/// and ends by `e`: its index.
pub(crate) open spec fn key_at(ks: Seq<u32>, whole: Seq<u8>, b: int, e: int, i: int) -> Option<int>
    decreases ks.len() - i,
{
    if i < 0 || i >= ks.len() {
        None
    } else if b + encode_scalar(ks[i]).len() <= e && literal_spec(whole, b, encode_scalar(ks[i])) {
        Some(i)
    } else {
        key_at(ks, whole, b, e, i + 1)
    }
}

/// The first of the members `ms[j..]` whose encoding is at `pos` of `s`:
/// the position past it.
pub(crate) open spec fn mem_at(ms: Seq<u32>, s: Seq<u8>, pos: int, j: int) -> Option<int>
    decreases ms.len() - j,
{
    if j < 0 || j >= ms.len() {
        None
    } else if literal_spec(s, pos, encode_scalar(ms[j])) {
        Some(pos + encode_scalar(ms[j]).len())
    } else {
        mem_at(ms, s, pos, j + 1)
    }
}

/// The wide caseless compare of the group's text `whole[b..e]` against the
/// window `s` at `pos`, the tables' lower-case map `t`, Turkish casing
/// `tk` and the keys `ks`: `None` where it bails, `Some(None)` where it
/// fails, `Some(Some(x))` where the window's text ends at `x`.
/// - A group unit below 0x80 pairs with the window's unit, below 0x80,
///   through `t` (BT-ref-iU); against a window unit at or above 0x80 it
///   fails, but bails at `K`, `k`, `S` and `s` (#1440).
/// - A group unit at or above 0x80, and under `tk` an `I` or `i`
///   ([`tk_unit`], BT-ref-tk): the first key whose encoding is there and
///   ends by `e` ([`key_at`]; none: a bail), then the first member of its
///   class ([`kclass`]) whose encoding is at the position ([`mem_at`];
///   none: a failure), each side moving past its own encoding.
pub(crate) open spec fn refw_walk(
    t: Seq<u8>,
    tk: bool,
    ks: Seq<u32>,
    s: Seq<u8>,
    whole: Seq<u8>,
    pos: int,
    b: int,
    e: int,
) -> Option<Option<int>>
    decreases e - b,
{
    if b >= e {
        Some(Some(pos))
    } else if !(0 <= pos < s.len()) || !(0 <= b < whole.len()) {
        Some(None)
    } else if whole[b] < 0x80 && !tk_unit(tk, whole[b]) {
        if s[pos] >= 0x80 {
            if kkss(whole[b] as int) {
                None
            } else {
                Some(None)
            }
        } else if lower_unit_spec(t, s[pos] as u32) == lower_unit_spec(t, whole[b] as u32) {
            refw_walk(t, tk, ks, s, whole, pos + 1, b + 1, e)
        } else {
            Some(None)
        }
    } else {
        match key_at(ks, whole, b, e, 0) {
            None => None,
            Some(i) => if 0 <= i < ks.len() && encode_scalar(ks[i]).len() > 0 && b + encode_scalar(ks[i]).len() <= e {
                match mem_at(kclass(ks[i], tk), s, pos, 0) {
                    None => Some(None),
                    Some(p2) => refw_walk(t, tk, ks, s, whole, p2, b + encode_scalar(ks[i]).len(), e),
                }
            } else {
                None
            },
        }
    }
}

/// What [`key_at`] finds: a key whose encoding is there and ends by `e`.
pub(crate) proof fn lemma_key_at(ks: Seq<u32>, whole: Seq<u8>, b: int, e: int, i: int)
    ensures
        key_at(ks, whole, b, e, i) matches Some(k) ==> i <= k < ks.len() && 0 <= k && b + encode_scalar(ks[k]).len() <= e
            && literal_spec(whole, b, encode_scalar(ks[k])),
    decreases ks.len() - i,
{
    if !(i < 0 || i >= ks.len()) && !(b + encode_scalar(ks[i]).len() <= e && literal_spec(whole, b, encode_scalar(ks[i]))) {
        lemma_key_at(ks, whole, b, e, i + 1);
    }
}

/// What [`mem_at`] finds: a member whose encoding is there, the position
/// past it.
pub(crate) proof fn lemma_mem_found(ms: Seq<u32>, s: Seq<u8>, pos: int, j: int) -> (k: int)
    requires
        mem_at(ms, s, pos, j) is Some,
    ensures
        j <= k < ms.len(),
        literal_spec(s, pos, encode_scalar(ms[k])),
        mem_at(ms, s, pos, j) == Some(pos + encode_scalar(ms[k]).len()),
    decreases ms.len() - j,
{
    if literal_spec(s, pos, encode_scalar(ms[j])) {
        j
    } else {
        lemma_mem_found(ms, s, pos, j + 1)
    }
}

/// Where [`mem_at`] finds nothing, no member's encoding is there.
pub(crate) proof fn lemma_mem_none(ms: Seq<u32>, s: Seq<u8>, pos: int, j: int)
    requires
        0 <= j,
        mem_at(ms, s, pos, j) is None,
    ensures
        forall|k: int| j <= k < ms.len() ==> !literal_spec(s, pos, encode_scalar(#[trigger] ms[k])),
    decreases ms.len() - j,
{
    if j < ms.len() {
        lemma_mem_none(ms, s, pos, j + 1);
    }
}

/// A scalar's encoding is one to four units.
proof fn lemma_enc_len(c: u32)
    requires
        is_scalar(c),
    ensures
        1 <= encode_scalar(c).len() <= 4,
{
}

/// The bridge: where the wide compare does not bail, it answers as UTF
/// mode's caseless walk (`spec::refu_walk`, VS-ref-iU), with the tables'
/// lower-case map ASCII's, on any subject; under Turkish casing too, with
/// the compare's Turkish form (BT-ref-tk), and under `CASELESS_RESTRICT`
/// (BT-refc, #2201), where the walk's bail at `K`, `k`, `S` or `s` against
/// a wide subject character covers the pairs it parts, and against a key
/// it drops nothing (`lemma_restrict_wkey`).
pub(crate) proof fn lemma_refw_walk(
    t: Seq<u8>,
    ks: Seq<u32>,
    opts: CaseOpts,
    whole: Seq<u8>,
    s: Seq<u8>,
    b: int,
    e: int,
    pos: int,
)
    requires
        lcc_ascii(t),
        opts.restrict ==> !opts.turkish,
        forall|i: int| 0 <= i < ks.len() ==> ckey(#[trigger] ks[i], opts.turkish),
        0 <= b <= e <= whole.len(),
        0 <= pos <= s.len(),
    ensures
        refw_walk(t, opts.turkish, ks, s, whole, pos, b, e) matches Some(r) ==> r == refu_walk(
            true,
            whole,
            s,
            b,
            e,
            pos,
            opts,
        ),
    decreases e - b,
{
    reveal(refu_walk);
    if b == e {
        return;
    }
    if pos == s.len() {
        reveal(char_at_spec);
        assert(char_at_spec(s, true, pos) is None);
        return;
    }
    let d = whole[b];
    let u = s[pos];
    let tk = opts.turkish;
    // Outside its Turkish branch (`I`, `i`), a group unit below 0x80
    // compares as without Turkish casing.
    let o2 = CaseOpts { turkish: false, ..opts };
    if d < 0x80 && !tk_unit(tk, d) {
        reveal(char_at_spec);
        assert(char_at_spec(whole, true, b) == Some((d as u32, 1int)));
        if u >= 0x80 {
            if kkss(d as int) {
                return;
            }
            // Only `K`, `k`, `S` and `s` among the units below 0x80 have a
            // character at or above U+0080 in their class
            // (`lemma_ascii_case`), so the window's character, at or above
            // U+0080 where one decodes, does not match.
            cg_pcre2_unicode::case::lemma_ascii_case(d as u32);
            if let Some((cc, cl)) = char_at_spec(s, true, pos) {
                if cc < 0x80 {
                    crate::vm::spec::lemma_ascii_read(s, true, pos, cc, cl);
                }
                assert(caseless_eq_spec(cc, d as u32, opts) == caseless_eq_spec(cc, d as u32, o2));
                assert(!caseless_eq_spec(cc, d as u32, opts));
            }
            return;
        }
        assert(char_at_spec(s, true, pos) == Some((u as u32, 1int)));
        lemma_eq_ascii(t, u as u32, d as u32, o2);
        assert(caseless_eq_spec(u as u32, d as u32, opts) == caseless_eq_spec(u as u32, d as u32, o2));
        if lower_unit_spec(t, u as u32) == lower_unit_spec(t, d as u32) {
            lemma_refw_walk(t, ks, opts, whole, s, b + 1, e, pos + 1);
        }
        return;
    }
    lemma_key_at(ks, whole, b, e, 0);
    if let Some(i) = key_at(ks, whole, b, e, 0) {
        let k = ks[i];
        assert(ckey(k, tk));
        lemma_ckey(k, tk);
        let n = encode_scalar(k).len() as int;
        lemma_enc_read(whole, b, k);
        assert(char_at_spec(whole, true, b) == Some((k, n)));
        let ms = kclass(k, tk);
        match mem_at(ms, s, pos, 0) {
            Some(p2) => {
                let j = lemma_mem_found(ms, s, pos, 0);
                let m = ms[j];
                assert(is_scalar(m));
                lemma_enc_read(s, pos, m);
                lemma_kclass(m, k, opts);
                assert(ms.contains(m));
                reveal(literal_spec);
                lemma_refw_walk(t, ks, opts, whole, s, b + n, e, p2);
            },
            None => {
                lemma_mem_none(ms, s, pos, 0);
                if let Some((c, cl)) = char_at_spec(s, true, pos) {
                    lemma_kclass(c, k, opts);
                    if ms.contains(c) {
                        let j = choose|j: int| 0 <= j < ms.len() && ms[j] == c;
                        assert(is_scalar(ms[j]));
                        lemma_read_enc(s, pos, c, cl);
                        assert(false);
                    }
                }
            },
        }
    }
}

// ---- The table ----

/// [`wclass`] as a value.
pub(crate) fn wclass_x(d: u32) -> (r: Vec<u32>)
    ensures
        r@ == wclass(d),
        r@.len() <= 6,
{
    let mut r: Vec<u32> = Vec::new();
    r.push(d);
    match cg_pcre2_unicode::case::other_case(d) {
        Some(o) => r.push(o),
        None => {},
    }
    let ghost r0 = r@;
    match cg_pcre2_unicode::case::caseless_set(d) {
        Some(set) => {
            let mut i: usize = 0;
            while i < set.len()
                invariant
                    i <= set@.len() <= 4,
                    r@ == r0 + set@.subrange(0, i as int),
                decreases set@.len() - i,
            {
                r.push(set[i]);
                i += 1;
                proof {
                    assert(r@ =~= r0 + set@.subrange(0, i as int));
                }
            }
            assert(set@.subrange(0, set@.len() as int) =~= set@);
        },
        None => {},
    }
    assert(r@ =~= wclass(d));
    r
}

/// `c` is a scalar at or above U+0080.
#[allow(clippy::manual_range_contains)]
fn wide_scalar_x(c: u32) -> (r: bool)
    ensures
        r == (is_scalar(c) && 0x80 <= c),
{
    !(c < 0x80 || c > 0x10FFFF || (0xD800 <= c && c <= 0xDFFF))
}

/// [`wkey`] as a value.
pub(crate) fn wkey_x(d: u32) -> (r: bool)
    ensures
        r == wkey(d),
{
    if !wide_scalar_x(d) {
        return false;
    }
    let ms = wclass_x(d);
    let mut j: usize = 0;
    while j < ms.len()
        invariant
            ms@ == wclass(d),
            j <= ms@.len(),
            forall|i: int| 0 <= i < j ==> is_scalar(#[trigger] wclass(d)[i]) && 0x80 <= wclass(d)[i],
        decreases ms@.len() - j,
    {
        if !wide_scalar_x(ms[j]) {
            return false;
        }
        j += 1;
    }
    true
}

/// Pushes the keys among `ms` that are not in `ks` yet.
fn push_keys(ks: &mut Vec<u32>, ms: &Vec<u32>)
    requires
        forall|i: int| 0 <= i < old(ks)@.len() ==> wkey(#[trigger] old(ks)@[i]),
    ensures
        forall|i: int| 0 <= i < final(ks)@.len() ==> wkey(#[trigger] final(ks)@[i]),
{
    let mut j: usize = 0;
    while j < ms.len()
        invariant
            j <= ms@.len(),
            forall|i: int| 0 <= i < ks@.len() ==> wkey(#[trigger] ks@[i]),
        decreases ms@.len() - j,
    {
        let d = ms[j];
        if wkey_x(d) {
            let mut seen = false;
            let mut i: usize = 0;
            while i < ks.len()
                invariant
                    i <= ks@.len(),
                decreases ks@.len() - i,
            {
                if ks[i] == d {
                    seen = true;
                }
                i += 1;
            }
            if !seen {
                ks.push(d);
            }
        }
        j += 1;
    }
}

/// The compare's table for `p`: the members of its caseless items
/// (`CharCaseless`, `CaselessSet`) that are keys, each once, at most
/// `max` of them. Any table is sound ([`lemma_refw_walk`] holds of every
/// list of keys); the program's own wide characters are the ones its
/// groups' text is likely to hold.
#[allow(clippy::vec_init_then_push)]
pub(crate) fn refw_keys_x(p: &Program<u8>, max: usize) -> (r: Vec<u32>)
    ensures
        forall|i: int| 0 <= i < r@.len() ==> wkey(#[trigger] r@[i]),
{
    let mut ks: Vec<u32> = Vec::new();
    let mut k: usize = 0;
    while k < p.insts.len() && ks.len() < max
        invariant
            k <= p.insts@.len(),
            forall|i: int| 0 <= i < ks@.len() ==> wkey(#[trigger] ks@[i]),
        decreases p.insts@.len() - k,
    {
        match p.insts[k] {
            Inst::CharCaseless(a, b) => {
                let mut ms: Vec<u32> = Vec::new();
                ms.push(a);
                ms.push(b);
                push_keys(&mut ks, &ms);
            },
            Inst::CaselessSet(i) => {
                if (i as usize) < p.sets.len() {
                    push_keys(&mut ks, &p.sets[i as usize]);
                }
            },
            _ => {},
        }
        k += 1;
    }
    ks
}



// ---- The member trie: the subject's side of the template ----

/// The candidates of `cs` whose unit `j` is `u`, in order.
pub(crate) open spec fn pick(cs: Seq<Seq<u8>>, j: int, u: u8) -> Seq<Seq<u8>>
    decreases cs.len(),
{
    if cs.len() == 0 {
        seq![]
    } else {
        let r = pick(cs.drop_last(), j, u);
        let e = cs.last();
        if 0 <= j < e.len() && e[j] == u {
            r.push(e)
        } else {
            r
        }
    }
}

/// What the trie at depth `j` answers for the candidates `cs` with the
/// position at `p`: `Some` of the position past the candidate there,
/// `None` (the backtrack routine) where none is. A candidate no longer
/// than `j` is there in full (all share the units before `j` with the
/// subject, [`tri_pre`]); else the unit at `p`, if any, narrows them.
pub(crate) open spec fn tri_ans(cs: Seq<Seq<u8>>, s: Seq<u8>, p: int, j: int) -> Option<int>
    decreases 5 - j,
{
    if cs.len() == 0 || j < 0 || j > 4 {
        None
    } else if cs[0].len() <= j {
        Some(p)
    } else if !(0 <= p < s.len()) {
        None
    } else {
        let f = pick(cs, j, s[p]);
        if f.len() == 0 {
            None
        } else {
            tri_ans(f, s, p + 1, j + 1)
        }
    }
}

/// The words of the trie at depth `j` over `cs`.
pub(crate) open spec fn tri_len(cs: Seq<Seq<u8>>, j: int) -> int
    decreases 5 - j, 1int, 0int,
{
    if cs.len() == 0 || j < 0 || j > 4 || cs[0].len() <= j {
        1
    } else {
        5 + 2 * cs.len() + kids_len(cs, j, 0)
    }
}

/// The words of the children `i..` of the trie's node at depth `j`.
pub(crate) open spec fn kids_len(cs: Seq<Seq<u8>>, j: int, i: int) -> int
    decreases 5 - j, 0int, cs.len() - i,
{
    if i < 0 || i >= cs.len() || j < 0 || j > 4 {
        0
    } else {
        tri_len(pick(cs, j, cs[i][j]), j + 1) + kids_len(cs, j, i + 1)
    }
}

/// Where the child `i` starts, the children starting at `k`.
pub(crate) open spec fn kaddr(k: int, cs: Seq<Seq<u8>>, j: int, i: int) -> int {
    k + kids_len(cs, j, 0) - kids_len(cs, j, i)
}

/// The dispatch of the trie's node at `d` from the candidate `i`: two
/// words each, `cmp w9, #cs[i][j]; b.eq` to the child `i`.
pub(crate) open spec fn dsp_insns(d: int, cs: Seq<Seq<u8>>, j: int, i: int, k: int) -> Seq<Insn>
    decreases cs.len() - i,
{
    if i < 0 || i >= cs.len() {
        seq![]
    } else {
        seq![Insn::CmpImm { n: 9, imm: cs[i][j] as u32 }, bc(d + 1, Cond::Eq, kaddr(k, cs, j, i))] + dsp_insns(
            d + 2,
            cs,
            j,
            i + 1,
            k,
        )
    }
}

/// The trie at `a` over the candidates `cs` at depth `j`: where none is
/// left, `b back`; where the first is matched in full, `b fin`; else the
/// unit at the position (to `back` past the window's end), the position
/// on, the dispatch over the candidates' unit `j` (`b back` past it), and
/// the children, each the trie over the candidates with that unit.
pub(crate) open spec fn tri_insns(a: int, cs: Seq<Seq<u8>>, j: int, back: int, fin: int) -> Seq<Insn>
    decreases 5 - j, 1int, 0int,
{
    if cs.len() == 0 || j < 0 || j > 4 {
        seq![b_to(a, back)]
    } else if cs[0].len() <= j {
        seq![b_to(a, fin)]
    } else {
        let d = a + 4;
        let k = d + 2 * cs.len() + 1;
        seq![Insn::CmpX2X1, bc(a + 1, Cond::Hs, back), Insn::LdrbSubject { t: 9, m: 2 }, Insn::AddX2] + dsp_insns(
            d,
            cs,
            j,
            0,
            k,
        ) + seq![b_to(d + 2 * cs.len(), back)] + kids_insns(k, cs, j, 0, back, fin)
    }
}

/// The children `i..` of the trie's node at depth `j`, from `k`.
pub(crate) open spec fn kids_insns(k: int, cs: Seq<Seq<u8>>, j: int, i: int, back: int, fin: int) -> Seq<Insn>
    decreases 5 - j, 0int, cs.len() - i,
{
    if i < 0 || i >= cs.len() || j < 0 || j > 4 {
        seq![]
    } else {
        let c = pick(cs, j, cs[i][j]);
        tri_insns(k, c, j + 1, back, fin) + kids_insns(k + tri_len(c, j + 1), cs, j, i + 1, back, fin)
    }
}

/// [`tri_insns`]' and [`kids_insns`]' lengths.
pub(crate) proof fn lemma_tri_len(a: int, cs: Seq<Seq<u8>>, j: int, back: int, fin: int)
    ensures
        tri_insns(a, cs, j, back, fin).len() == tri_len(cs, j),
        tri_len(cs, j) >= 1,
    decreases 5 - j, 1int, 0int,
{
    if !(cs.len() == 0 || j < 0 || j > 4 || cs[0].len() <= j) {
        let d = a + 4;
        let k = d + 2 * cs.len() + 1;
        lemma_dsp_len(d, cs, j, 0, k);
        lemma_kids_len(k, cs, j, 0, back, fin);
    }
}

/// [`dsp_insns`]' length.
pub(crate) proof fn lemma_dsp_len(d: int, cs: Seq<Seq<u8>>, j: int, i: int, k: int)
    requires
        0 <= i <= cs.len(),
    ensures
        dsp_insns(d, cs, j, i, k).len() == 2 * (cs.len() - i),
    decreases cs.len() - i,
{
    if i < cs.len() {
        lemma_dsp_len(d + 2, cs, j, i + 1, k);
    }
}

/// [`kids_insns`]' length.
pub(crate) proof fn lemma_kids_len(k: int, cs: Seq<Seq<u8>>, j: int, i: int, back: int, fin: int)
    ensures
        kids_insns(k, cs, j, i, back, fin).len() == kids_len(cs, j, i),
        kids_len(cs, j, i) >= 0,
    decreases 5 - j, 0int, cs.len() - i,
{
    if !(i < 0 || i >= cs.len() || j < 0 || j > 4) {
        let c = pick(cs, j, cs[i][j]);
        lemma_tri_len(k, c, j + 1, back, fin);
        lemma_kids_len(k + tri_len(c, j + 1), cs, j, i + 1, back, fin);
    }
}

/// The child `m` of the trie's node at depth `j` is at its address.
proof fn lemma_kid_at(is: Seq<Insn>, k: int, cs: Seq<Seq<u8>>, j: int, i: int, m: int, back: int, fin: int)
    requires
        at_code(is, kaddr(k, cs, j, i), kids_insns(kaddr(k, cs, j, i), cs, j, i, back, fin)),
        0 <= i <= m < cs.len(),
        0 <= j <= 4,
    ensures
        at_code(is, kaddr(k, cs, j, m), tri_insns(kaddr(k, cs, j, m), pick(cs, j, cs[m][j]), j + 1, back, fin)),
    decreases m - i,
{
    let a = kaddr(k, cs, j, i);
    let c = pick(cs, j, cs[i][j]);
    let t = tri_insns(a, c, j + 1, back, fin);
    lemma_tri_len(a, c, j + 1, back, fin);
    lemma_at_code_split(is, a, t, kids_insns(a + tri_len(c, j + 1), cs, j, i + 1, back, fin));
    if m > i {
        assert(kaddr(k, cs, j, i + 1) == a + tri_len(c, j + 1));
        lemma_kid_at(is, k, cs, j, i + 1, m, back, fin);
    }
}

/// `d` is `c` but for the position, x9 and the flags.
pub(crate) open spec fn kept29(d: Bm, c: Bm) -> bool {
    &&& regs_ok(d.m)
    &&& forall|r: int| 0 <= r < 32 && r != 2 && r != 9 ==> #[trigger] d.m.x[r] == c.m.x[r]
    &&& d.blk == c.blk
    &&& d.fr == c.fr
}

/// The first candidate from `i` whose unit `j` is `u`.
pub(crate) open spec fn first_at(cs: Seq<Seq<u8>>, j: int, i: int, u: int) -> Option<int>
    decreases cs.len() - i,
{
    if i < 0 || i >= cs.len() {
        None
    } else if cs[i][j] as int == u {
        Some(i)
    } else {
        first_at(cs, j, i + 1, u)
    }
}

/// The dispatch from the candidate `i` at `d` with the unit `u` in w9: to
/// the first candidate's child whose unit `j` is `u`, else past the
/// dispatch.
proof fn lemma_dsp_run(is: Seq<Insn>, c: Bm, mem: BMem, d: int, cs: Seq<Seq<u8>>, j: int, i: int, k: int) -> (r: (nat, Bm))
    requires
        at_code(is, d, dsp_insns(d, cs, j, i, k)),
        0 <= i <= cs.len(),
        c.m.pc == d,
        regs_ok(c.m),
        0 <= c.m.x[9] < 256,
        place(d + 2 * (cs.len() - i)),
        0 <= d,
        forall|m: int| i <= m < cs.len() ==> place(#[trigger] kaddr(k, cs, j, m)),
    ensures
        exec_b(is, c, mem, r.0) == Some(r.1),
        r.1.m.x == c.m.x,
        r.1.blk == c.blk && r.1.fr == c.fr,
        regs_ok(r.1.m),
        r.1.m.pc == match first_at(cs, j, i, c.m.x[9]) {
            Some(m) => kaddr(k, cs, j, m),
            None => d + 2 * (cs.len() - i),
        },
    decreases cs.len() - i,
{
    if i >= cs.len() {
        assert(exec_b(is, c, mem, 0) == Some(c)) by {
            reveal_with_fuel(exec_b, 1);
        }
        return (0, c);
    }
    let h = seq![Insn::CmpImm { n: 9, imm: cs[i][j] as u32 }, bc(d + 1, Cond::Eq, kaddr(k, cs, j, i))];
    assert(dsp_insns(d, cs, j, i, k) == h + dsp_insns(d + 2, cs, j, i + 1, k));
    lemma_at_code_split(is, d, h, dsp_insns(d + 2, cs, j, i + 1, k));
    lemma_dsp_len(d + 2, cs, j, i + 1, k);
    lemma_at(is, d, h, 0);
    lemma_at(is, d, h, 1);
    lemma_s_cmp9(is, c, mem, cs[i][j] as u32);
    let c1 = exec_b(is, c, mem, 1)->0;
    lemma_s_bc(is, c1, mem, Cond::Eq, kaddr(k, cs, j, i));
    let c2 = exec_b(is, c1, mem, 1)->0;
    lemma_then(is, c, c1, c2, mem, 1, 1);
    if c.m.x[9] == cs[i][j] as int {
        return (2, c2);
    }
    let (n, e) = lemma_dsp_run(is, c2, mem, d + 2, cs, j, i + 1, k);
    lemma_then(is, c, c2, e, mem, 2, n);
    ((2 + n) as nat, e)
}

/// The first candidate whose unit `j` is `u` has a child of the candidates
/// with that unit; none has where no candidate has it.
proof fn lemma_first_at(cs: Seq<Seq<u8>>, j: int, i: int, u: u8)
    requires
        0 <= i,
        0 <= j,
        forall|m: int| 0 <= m < cs.len() ==> j < (#[trigger] cs[m]).len(),
    ensures
        first_at(cs, j, i, u as int) matches Some(m) ==> i <= m < cs.len() && cs[m][j] == u,
        first_at(cs, j, i, u as int) is None ==> forall|m: int| i <= m < cs.len() ==> (#[trigger] cs[m])[j] != u,
    decreases cs.len() - i,
{
    if i < cs.len() && cs[i][j] != u {
        lemma_first_at(cs, j, i + 1, u);
    }
}

/// No candidate of `cs` is a proper prefix of another.
pub(crate) open spec fn pfree(cs: Seq<Seq<u8>>) -> bool {
    forall|m1: int, m2: int|
        0 <= m1 < cs.len() && 0 <= m2 < cs.len() && (#[trigger] cs[m1]).len() <= (#[trigger] cs[m2]).len()
            && cs[m2].subrange(0, cs[m1].len() as int) == cs[m1] ==> cs[m1] == cs[m2]
}

/// The candidates of a trie's node at depth `j`: one to four units long,
/// at least `j`, the same in their units before `j`, none a proper prefix
/// of another.
pub(crate) open spec fn tw(cs: Seq<Seq<u8>>, j: int) -> bool {
    &&& forall|m: int| 0 <= m < cs.len() ==> j <= (#[trigger] cs[m]).len() <= 4
    &&& forall|m1: int, m2: int, i: int|
        0 <= m1 < cs.len() && 0 <= m2 < cs.len() && 0 <= i < j ==> #[trigger] cs[m1][i] == #[trigger] cs[m2][i]
    &&& pfree(cs)
}

/// The candidates [`pick`] keeps are candidates with that unit, and it
/// keeps each.
proof fn lemma_pick(cs: Seq<Seq<u8>>, j: int, u: u8)
    requires
        0 <= j,
    ensures
        forall|m: int| 0 <= m < pick(cs, j, u).len() ==> cs.contains(#[trigger] pick(cs, j, u)[m]),
        forall|m: int| 0 <= m < pick(cs, j, u).len() ==> j < (#[trigger] pick(cs, j, u)[m]).len(),
        forall|m: int| 0 <= m < pick(cs, j, u).len() ==> (#[trigger] pick(cs, j, u)[m])[j] == u,
        forall|m: int| 0 <= m < cs.len() && 0 <= j < (#[trigger] cs[m]).len() && cs[m][j] == u ==> pick(cs, j, u).contains(cs[m]),
    decreases cs.len(),
{
    if cs.len() == 0 {
        return;
    }
    let d = cs.drop_last();
    let r = pick(d, j, u);
    let e = cs.last();
    let p = pick(cs, j, u);
    lemma_pick(d, j, u);
    assert forall|m: int| 0 <= m < p.len() implies cs.contains(#[trigger] p[m]) && 0 <= j && j < p[m].len() && p[m][j] == u by {
        if m < r.len() {
            assert(p[m] == r[m]);
            assert(d.contains(r[m]));
            let k = choose|k: int| 0 <= k < d.len() && d[k] == r[m];
            assert(cs[k] == d[k]);
        } else {
            assert(p[m] == e);
            assert(cs[cs.len() - 1] == e);
        }
    }
    assert forall|m: int| 0 <= m < cs.len() && 0 <= j < (#[trigger] cs[m]).len() && cs[m][j] == u implies p.contains(cs[m]) by {
        if m < cs.len() - 1 {
            assert(d[m] == cs[m]);
            assert(r.contains(d[m]));
            let k = choose|k: int| 0 <= k < r.len() && r[k] == d[m];
            assert(p[k] == r[k]);
        } else {
            assert(p[p.len() - 1] == e);
        }
    }
}

/// [`pick`] keeps a node's shape one deeper.
proof fn lemma_pick_tw(cs: Seq<Seq<u8>>, j: int, u: u8)
    requires
        tw(cs, j),
        0 <= j,
    ensures
        tw(pick(cs, j, u), j + 1),
{
    lemma_pick(cs, j, u);
    let f = pick(cs, j, u);
    assert forall|m: int| 0 <= m < f.len() implies j + 1 <= (#[trigger] f[m]).len() <= 4 by {
        assert(cs.contains(f[m]));
    }
    assert forall|m1: int, m2: int, i: int|
        0 <= m1 < f.len() && 0 <= m2 < f.len() && 0 <= i < j + 1 implies #[trigger] f[m1][i] == #[trigger] f[m2][i] by {
        assert(cs.contains(f[m1]));
        assert(cs.contains(f[m2]));
        if i < j {
            let a = choose|a: int| 0 <= a < cs.len() && cs[a] == f[m1];
            let b = choose|b: int| 0 <= b < cs.len() && cs[b] == f[m2];
            assert(cs[a][i] == cs[b][i]);
        }
    }
    assert forall|m1: int, m2: int|
        0 <= m1 < f.len() && 0 <= m2 < f.len() && (#[trigger] f[m1]).len() <= (#[trigger] f[m2]).len()
            && f[m2].subrange(0, f[m1].len() as int) == f[m1] implies f[m1] == f[m2] by {
        assert(cs.contains(f[m1]));
        assert(cs.contains(f[m2]));
        let a = choose|a: int| 0 <= a < cs.len() && cs[a] == f[m1];
        let b = choose|b: int| 0 <= b < cs.len() && cs[b] == f[m2];
        assert(cs[a].len() <= cs[b].len());
    }
}

/// Where the first candidate is longer than `j`, every one is.
proof fn lemma_tw_long(cs: Seq<Seq<u8>>, j: int)
    requires
        tw(cs, j),
        cs.len() > 0,
        cs[0].len() > j,
    ensures
        forall|m: int| 0 <= m < cs.len() ==> j < (#[trigger] cs[m]).len(),
{
    assert forall|m: int| 0 <= m < cs.len() implies j < (#[trigger] cs[m]).len() by {
        if cs[m].len() <= j {
            assert(cs[m].len() == j);
            assert forall|i: int| 0 <= i < j implies cs[0].subrange(0, j)[i] == cs[m][i] by {
                assert(cs[0][i] == cs[m][i]);
            }
            assert(cs[0].subrange(0, cs[m].len() as int) =~= cs[m]);
            assert(cs[m].len() <= cs[0].len());
        }
    }
}

/// The children's words fall as `i` rises.
proof fn lemma_kids_mono(cs: Seq<Seq<u8>>, j: int, i: int, m: int)
    requires
        0 <= i <= m,
    ensures
        kids_len(cs, j, m) <= kids_len(cs, j, i),
        kids_len(cs, j, m) >= 0,
    decreases m - i,
{
    lemma_kids_len(0, cs, j, m, 0, 0);
    if i < m {
        lemma_kids_mono(cs, j, i + 1, m);
        if i < cs.len() && 0 <= j <= 4 {
            lemma_tri_len(0, pick(cs, j, cs[i][j]), j + 1, 0, 0);
        }
    }
}

/// The trie's run from `a` ([`tri_insns`]): to `fin` with the position
/// where [`tri_ans`] says, else to `back`; only the position (forward),
/// x9 and the flags change.
proof fn lemma_tri_run(is: Seq<Insn>, c: Bm, mem: BMem, a: int, cs: Seq<Seq<u8>>, j: int, back: int, fin: int) -> (r: (nat, Bm))
    requires
        at_code(is, a, tri_insns(a, cs, j, back, fin)),
        tw(cs, j),
        0 <= j,
        c.m.pc == a,
        regs_ok(c.m),
        c.m.x[1] == mem.subj.len(),
        0 <= c.m.x[2] <= c.m.x[1],
        c.m.x[1] < 0x8000_0000_0000_0000,
        0 <= a,
        place(a + tri_len(cs, j)),
        place(back),
        place(fin),
    ensures
        r.0 >= 1,
        exec_b(is, c, mem, r.0) == Some(r.1),
        kept29(r.1, c),
        r.1.m.pc == match tri_ans(cs, mem.subj, c.m.x[2], j) {
            Some(_) => fin,
            None => back,
        },
        tri_ans(cs, mem.subj, c.m.x[2], j) matches Some(x) ==> r.1.m.x[2] == x,
        c.m.x[2] <= r.1.m.x[2] <= c.m.x[1],
    decreases 5 - j,
{
    let s = mem.subj;
    let p = c.m.x[2];
    lemma_tri_len(a, cs, j, back, fin);
    if cs.len() == 0 || j > 4 || cs[0].len() <= j {
        let t = tri_insns(a, cs, j, back, fin);
        lemma_at(is, a, t, 0);
        let to = if cs.len() == 0 || j > 4 {
            back
        } else {
            fin
        };
        lemma_s_b(is, c, mem, to);
        return (1, exec_b(is, c, mem, 1)->0);
    }
    let d = a + 4;
    let k = d + 2 * cs.len() + 1;
    let h = seq![Insn::CmpX2X1, bc(a + 1, Cond::Hs, back), Insn::LdrbSubject { t: 9, m: 2 }, Insn::AddX2];
    let ds = dsp_insns(d, cs, j, 0, k);
    let tl = seq![b_to(d + 2 * cs.len(), back)];
    let ks = kids_insns(k, cs, j, 0, back, fin);
    assert(tri_insns(a, cs, j, back, fin) == h + ds + tl + ks);
    lemma_dsp_len(d, cs, j, 0, k);
    lemma_kids_len(k, cs, j, 0, back, fin);
    lemma_at_code_split(is, a, h + ds + tl, ks);
    lemma_at_code_split(is, a, h + ds, tl);
    lemma_at_code_split(is, a, h, ds);
    lemma_at(is, a, h, 0);
    lemma_at(is, a, h, 1);
    lemma_s_cmp21(is, c, mem);
    let c1 = exec_b(is, c, mem, 1)->0;
    lemma_s_bc(is, c1, mem, Cond::Hs, back);
    let c2 = exec_b(is, c1, mem, 1)->0;
    lemma_then(is, c, c1, c2, mem, 1, 1);
    if p >= s.len() {
        return (2, c2);
    }
    lemma_at(is, a, h, 2);
    lemma_at(is, a, h, 3);
    lemma_s_ldrb(is, c2, mem, 9, 2);
    let c3 = exec_b(is, c2, mem, 1)->0;
    lemma_then(is, c, c2, c3, mem, 2, 1);
    lemma_s_add2(is, c3, mem);
    let c4 = exec_b(is, c3, mem, 1)->0;
    lemma_then(is, c, c3, c4, mem, 3, 1);
    let u = s[p];
    assert(c4.m.x[9] == u as int && c4.m.x[2] == p + 1 && c4.m.pc == d);
    assert forall|m: int| 0 <= m < cs.len() implies place(#[trigger] kaddr(k, cs, j, m)) by {
        lemma_kids_mono(cs, j, 0, m);
    }
    let (n1, c5) = lemma_dsp_run(is, c4, mem, d, cs, j, 0, k);
    lemma_then(is, c, c4, c5, mem, 4, n1);
    lemma_tw_long(cs, j);
    lemma_first_at(cs, j, 0, u);
    lemma_pick(cs, j, u);
    let f = pick(cs, j, u);
    match first_at(cs, j, 0, u as int) {
        None => {
            if f.len() > 0 {
                assert(cs.contains(f[0]));
                let b = choose|b: int| 0 <= b < cs.len() && cs[b] == f[0];
                assert(cs[b][j] == u);
            }
            lemma_at(is, a + h.len() + ds.len(), tl, 0);
            lemma_s_b(is, c5, mem, back);
            let c6 = exec_b(is, c5, mem, 1)->0;
            lemma_then(is, c, c5, c6, mem, (4 + n1) as nat, 1);
            ((5 + n1) as nat, c6)
        },
        Some(m) => {
            assert(cs[m][j] == u);
            assert(f.contains(cs[m]));
            lemma_kid_at(is, k, cs, j, 0, m, back, fin);
            let ka = kaddr(k, cs, j, m);
            lemma_kids_mono(cs, j, 0, m + 1);
            assert(kids_len(cs, j, m) == tri_len(f, j + 1) + kids_len(cs, j, m + 1));
            lemma_pick_tw(cs, j, u);
            let (n2, c6) = lemma_tri_run(is, c5, mem, ka, f, j + 1, back, fin);
            lemma_then(is, c, c5, c6, mem, (4 + n1) as nat, n2);
            ((4 + n1 + n2) as nat, c6)
        },
    }
}

/// What the trie answers over candidates that share their first `j`
/// units with the subject at `p0`: past the candidate there, or nothing
/// where none is.
proof fn lemma_tri_ans(cs: Seq<Seq<u8>>, s: Seq<u8>, p0: int, j: int)
    requires
        tw(cs, j),
        0 <= j,
        0 <= p0,
        p0 + j <= s.len(),
        forall|m: int, i: int| 0 <= m < cs.len() && 0 <= i < j ==> #[trigger] cs[m][i] == s[p0 + i],
    ensures
        (forall|m: int| 0 <= m < cs.len() ==> !literal_spec(s, p0, #[trigger] cs[m])) ==> tri_ans(cs, s, p0 + j, j) is None,
        forall|m: int|
            0 <= m < cs.len() && literal_spec(s, p0, #[trigger] cs[m]) ==> tri_ans(cs, s, p0 + j, j) == Some(p0 + cs[m].len()),
    decreases 5 - j,
{
    reveal(literal_spec);
    if cs.len() == 0 || j > 4 {
        if cs.len() > 0 {
            assert(j <= cs[0].len() <= 4);
        }
        return;
    }
    if cs[0].len() <= j {
        assert(s.subrange(p0, p0 + cs[0].len()) =~= cs[0]);
        assert(literal_spec(s, p0, cs[0]));
        assert forall|m: int| 0 <= m < cs.len() && literal_spec(s, p0, #[trigger] cs[m]) implies cs[m].len() == cs[0].len() by {
            assert(cs[0].len() <= cs[m].len());
            assert(cs[m].subrange(0, cs[0].len() as int) =~= cs[0]) by {
                assert forall|i: int| 0 <= i < cs[0].len() implies cs[m][i] == cs[0][i] by {
                    assert(s.subrange(p0, p0 + cs[m].len())[i] == cs[m][i]);
                }
            }
        }
        return;
    }
    lemma_tw_long(cs, j);
    let p = p0 + j;
    if p >= s.len() {
        assert forall|m: int| 0 <= m < cs.len() implies !literal_spec(s, p0, #[trigger] cs[m]) by {
            assert(cs[m].len() > j);
        }
        return;
    }
    let u = s[p];
    let f = pick(cs, j, u);
    lemma_pick(cs, j, u);
    lemma_pick_tw(cs, j, u);
    // A candidate there has `u` at `j`, so it is one of `f`; and `f`'s share
    // their first `j + 1` units with the subject.
    assert forall|m: int| 0 <= m < cs.len() && literal_spec(s, p0, #[trigger] cs[m]) implies f.contains(cs[m]) by {
        assert(s.subrange(p0, p0 + cs[m].len())[j] == cs[m][j]);
    }
    assert forall|m: int, i: int| 0 <= m < f.len() && 0 <= i < j + 1 implies #[trigger] f[m][i] == s[p0 + i] by {
        assert(cs.contains(f[m]));
        let b = choose|b: int| 0 <= b < cs.len() && cs[b] == f[m];
        if i < j {
            assert(cs[b][i] == s[p0 + i]);
        }
    }
    if f.len() == 0 {
        assert forall|m: int| 0 <= m < cs.len() implies !literal_spec(s, p0, #[trigger] cs[m]) by {
            if literal_spec(s, p0, cs[m]) {
                assert(f.contains(cs[m]));
            }
        }
        return;
    }
    lemma_tri_ans(f, s, p0, j + 1);
    assert forall|m: int| 0 <= m < cs.len() && literal_spec(s, p0, #[trigger] cs[m]) implies tri_ans(cs, s, p0 + j, j) == Some(
        p0 + cs[m].len(),
    ) by {
        assert(f.contains(cs[m]));
        let b = choose|b: int| 0 <= b < f.len() && f[b] == cs[m];
        assert(literal_spec(s, p0, f[b]));
    }
    assert((forall|m: int| 0 <= m < cs.len() ==> !literal_spec(s, p0, #[trigger] cs[m])) ==> forall|m: int|
        0 <= m < f.len() ==> !literal_spec(s, p0, #[trigger] f[m])) by {
        assert forall|m: int| 0 <= m < f.len() && (forall|m: int| 0 <= m < cs.len() ==> !literal_spec(s, p0, #[trigger] cs[m]))
            implies !literal_spec(s, p0, #[trigger] f[m]) by {
            assert(cs.contains(f[m]));
            let b = choose|b: int| 0 <= b < cs.len() && cs[b] == f[m];
            assert(!literal_spec(s, p0, cs[b]));
        }
    }
}

/// Two scalars' encodings, one a prefix of the other, are the same.
proof fn lemma_enc_pfree(c1: u32, c2: u32)
    requires
        is_scalar(c1),
        is_scalar(c2),
        encode_scalar(c1).len() <= encode_scalar(c2).len(),
        encode_scalar(c2).subrange(0, encode_scalar(c1).len() as int) == encode_scalar(c1),
    ensures
        encode_scalar(c1) == encode_scalar(c2),
{
    let s = encode_scalar(c2);
    reveal(literal_spec);
    assert(s.subrange(0, s.len() as int) =~= s);
    lemma_enc_read(s, 0, c1);
    lemma_enc_read(s, 0, c2);
}

/// The encodings of `ms`.
pub(crate) open spec fn encs(ms: Seq<u32>) -> Seq<Seq<u8>> {
    Seq::new(ms.len(), |i: int| encode_scalar(ms[i]))
}

/// The trie over a class's encodings answers as [`mem_at`]: past the
/// member whose encoding is at the position, else nothing.
pub(crate) proof fn lemma_tri_mem(ms: Seq<u32>, s: Seq<u8>, pos: int)
    requires
        forall|m: int| 0 <= m < ms.len() ==> is_scalar(#[trigger] ms[m]),
        0 <= pos <= s.len(),
    ensures
        tw(encs(ms), 0),
        tri_ans(encs(ms), s, pos, 0) == mem_at(ms, s, pos, 0),
{
    let cs = encs(ms);
    assert forall|m: int| 0 <= m < cs.len() implies 0 <= (#[trigger] cs[m]).len() <= 4 by {
        lemma_enc_len(ms[m]);
    }
    assert forall|m1: int, m2: int|
        0 <= m1 < cs.len() && 0 <= m2 < cs.len() && (#[trigger] cs[m1]).len() <= (#[trigger] cs[m2]).len()
            && cs[m2].subrange(0, cs[m1].len() as int) == cs[m1] implies cs[m1] == cs[m2] by {
        lemma_enc_pfree(ms[m1], ms[m2]);
    }
    lemma_tri_ans(cs, s, pos, 0);
    if mem_at(ms, s, pos, 0) is None {
        lemma_mem_none(ms, s, pos, 0);
        assert forall|m: int| 0 <= m < cs.len() implies !literal_spec(s, pos, #[trigger] cs[m]) by {
            assert(cs[m] == encode_scalar(ms[m]));
        }
    } else {
        let k = lemma_mem_found(ms, s, pos, 0);
        assert(cs[k] == encode_scalar(ms[k]));
    }
}


// ---- The keys: the group's side of the template ----

/// The compares at `a` of a key's units `kb[j..]` against the group's
/// text, the cursor x15 one on before each but the first: to the pad
/// `pad(j)` past the group's end or the window's, or where the unit
/// differs; eight words a unit (seven for the first).
pub(crate) open spec fn kchk_insns(a: int, kb: Seq<u8>, j: int, p0: int) -> Seq<Insn>
    decreases kb.len() - j,
{
    if j < 0 || j >= kb.len() {
        seq![]
    } else {
        let pd = kpad(p0, j);
        let h = if j == 0 {
            seq![]
        } else {
            seq![Insn::AddImm { d: 15, n: 15, imm: 1 }]
        };
        let b = a + h.len();
        h + seq![
            Insn::CmpReg { n: 15, m: 14 },
            bc(b + 1, Cond::Hs, pd),
            Insn::CmpReg { n: 15, m: 1 },
            bc(b + 3, Cond::Hs, pd),
            Insn::LdrbSubject { t: 9, m: 15 },
            Insn::CmpImm { n: 9, imm: kb[j] as u32 },
            bc(b + 6, Cond::Ne, pd),
        ] + kchk_insns(b + 7, kb, j + 1, p0)
    }
}

/// The pad for a miss at unit `j`, the pads at `p0`: `b next` for the
/// first, `sub x15, x15, #j; b next` for the others.
pub(crate) open spec fn kpad(p0: int, j: int) -> int {
    if j == 0 {
        p0
    } else {
        p0 + 2 * j - 1
    }
}

/// The pads at `p0` from unit `j` of a key of `n` units.
pub(crate) open spec fn pads_insns(p0: int, n: int, j: int, next: int) -> Seq<Insn>
    decreases n - j,
{
    if j < 0 || j >= n {
        seq![]
    } else if j == 0 {
        seq![b_to(p0, next)] + pads_insns(p0, n, 1, next)
    } else {
        seq![Insn::SubImm { d: 15, n: 15, imm: j as u32 }, b_to(kpad(p0, j) + 1, next)] + pads_insns(p0, n, j + 1, next)
    }
}

/// A key's words: its compares, the cursor past it, its class's trie and
/// its pads.
pub(crate) open spec fn key_len(kb: Seq<u8>, cs: Seq<Seq<u8>>) -> int {
    8 * kb.len() + tri_len(cs, 0) + 2 * kb.len() - 1
}

/// The key `kb` at `a` with its class's encodings `cs`: its compares,
/// `add x15, x15, #1`, the trie over `cs` (to `fin`, the loop's head, or
/// `back`), then the pads to `next`, the next key.
pub(crate) open spec fn key_insns(a: int, kb: Seq<u8>, cs: Seq<Seq<u8>>, next: int, back: int, fin: int) -> Seq<Insn> {
    let n = kb.len() as int;
    let t = a + 8 * n;
    let p0 = t + tri_len(cs, 0);
    kchk_insns(a, kb, 0, p0) + seq![Insn::AddImm { d: 15, n: 15, imm: 1 }] + tri_insns(t, cs, 0, back, fin) + pads_insns(
        p0,
        n,
        0,
        next,
    )
}

/// The keys `i..` at `a`, then `b bail`.
pub(crate) open spec fn keys_insns(
    a: int,
    kes: Seq<Seq<u8>>,
    cls: Seq<Seq<Seq<u8>>>,
    i: int,
    back: int,
    fin: int,
    bail: int,
) -> Seq<Insn>
    decreases kes.len() - i,
{
    if i < 0 || i >= kes.len() || i >= cls.len() {
        seq![b_to(a, bail)]
    } else {
        let next = a + key_len(kes[i], cls[i]);
        key_insns(a, kes[i], cls[i], next, back, fin) + keys_insns(next, kes, cls, i + 1, back, fin, bail)
    }
}

/// The keys' words.
pub(crate) open spec fn keys_len(kes: Seq<Seq<u8>>, cls: Seq<Seq<Seq<u8>>>, i: int) -> int
    decreases kes.len() - i,
{
    if i < 0 || i >= kes.len() || i >= cls.len() {
        1
    } else {
        key_len(kes[i], cls[i]) + keys_len(kes, cls, i + 1)
    }
}

/// [`kchk_insns`]' length.
proof fn lemma_kchk_len(a: int, kb: Seq<u8>, j: int, p0: int)
    requires
        0 <= j <= kb.len(),
    ensures
        kchk_insns(a, kb, j, p0).len() == if j == 0 && kb.len() > 0 {
            8 * kb.len() - 1
        } else {
            8 * (kb.len() - j)
        },
    decreases kb.len() - j,
{
    if j < kb.len() {
        let h: Seq<Insn> = if j == 0 {
            seq![]
        } else {
            seq![Insn::AddImm { d: 15, n: 15, imm: 1 }]
        };
        lemma_kchk_len(a + h.len() + 7, kb, j + 1, p0);
    }
}

/// [`pads_insns`]' length.
proof fn lemma_pads_len(p0: int, n: int, j: int, next: int)
    requires
        0 <= j <= n,
    ensures
        pads_insns(p0, n, j, next).len() == if j == 0 && n > 0 {
            2 * n - 1
        } else {
            2 * (n - j)
        },
    decreases n - j,
{
    if j < n {
        lemma_pads_len(p0, n, j + 1, next);
    }
}

/// `d` is `c` but for x9, x15 and the flags.
pub(crate) open spec fn kept915(d: Bm, c: Bm) -> bool {
    &&& regs_ok(d.m)
    &&& forall|r: int| 0 <= r < 32 && r != 9 && r != 15 ==> #[trigger] d.m.x[r] == c.m.x[r]
    &&& d.blk == c.blk
    &&& d.fr == c.fr
}

/// The key's units `kb[j..]` are at `cb + j..` of `s`, ending by `e`.
pub(crate) open spec fn key_there(s: Seq<u8>, cb: int, e: int, kb: Seq<u8>, j: int) -> bool {
    &&& cb + kb.len() <= e
    &&& forall|i: int| j <= i < kb.len() ==> s[cb + i] == #[trigger] kb[i]
}

/// The key's compares from unit `j` ([`kchk_insns`]): on past them with
/// the cursor on its last unit where the key is there, else to the pad of
/// the first unit that misses, the cursor on it (`r.2`).
proof fn lemma_kchk_run(is: Seq<Insn>, c: Bm, mem: BMem, a: int, kb: Seq<u8>, j: int, p0: int, cb: int) -> (r: (
    nat,
    Bm,
    int,
))
    requires
        at_code(is, a, kchk_insns(a, kb, j, p0)),
        0 <= j < kb.len() <= 4,
        c.m.pc == a,
        regs_ok(c.m),
        c.m.x[1] == mem.subj.len(),
        c.m.x[1] < 0x8000_0000_0000_0000,
        0 <= cb,
        cb + j <= c.m.x[14] <= c.m.x[1],
        c.m.x[15] == if j == 0 {
            cb
        } else {
            cb + j - 1
        },
        0 <= a,
        place(a + 8 * (kb.len() - j)),
        place(p0 + 2 * kb.len() - 1),
        0 <= p0,
    ensures
        exec_b(is, c, mem, r.0) == Some(r.1),
        r.0 >= 1,
        kept915(r.1, c),
        key_there(mem.subj, cb, c.m.x[14], kb, j) ==> r.1.m.pc == a + kchk_insns(a, kb, j, p0).len() && r.1.m.x[15] == cb
            + kb.len() - 1,
        !key_there(mem.subj, cb, c.m.x[14], kb, j) ==> j <= r.2 < kb.len() && r.1.m.pc == kpad(p0, r.2) && r.1.m.x[15] == cb
            + r.2,
    decreases kb.len() - j,
{
    let s = mem.subj;
    let e = c.m.x[14];
    let pd = kpad(p0, j);
    let h: Seq<Insn> = if j == 0 {
        seq![]
    } else {
        seq![Insn::AddImm { d: 15, n: 15, imm: 1 }]
    };
    let b = a + h.len();
    let body = seq![
        Insn::CmpReg { n: 15, m: 14 },
        bc(b + 1, Cond::Hs, pd),
        Insn::CmpReg { n: 15, m: 1 },
        bc(b + 3, Cond::Hs, pd),
        Insn::LdrbSubject { t: 9, m: 15 },
        Insn::CmpImm { n: 9, imm: kb[j] as u32 },
        bc(b + 6, Cond::Ne, pd),
    ];
    let rest = kchk_insns(b + 7, kb, j + 1, p0);
    assert(kchk_insns(a, kb, j, p0) == h + body + rest);
    lemma_kchk_len(b + 7, kb, j + 1, p0);
    lemma_at_code_split(is, a, h + body, rest);
    lemma_at_code_split(is, a, h, body);
    let mut c0 = c;
    let mut n0: nat = 0;
    if j > 0 {
        lemma_at(is, a, h, 0);
        lemma_s_addimm(is, c, mem, 15, 15, 1);
        c0 = exec_b(is, c, mem, 1)->0;
        vstd::arithmetic::div_mod::lemma_small_mod((cb + j) as nat, m64() as nat);
        n0 = 1;
    } else {
        assert(exec_b(is, c, mem, 0) == Some(c)) by {
            reveal_with_fuel(exec_b, 1);
        }
    }
    assert(c0.m.x[15] == cb + j && c0.m.pc == b && exec_b(is, c, mem, n0) == Some(c0));
    assert(kept915(c0, c));
    lemma_at(is, b, body, 0);
    lemma_at(is, b, body, 1);
    lemma_s_cmpreg(is, c0, mem, 15, 14);
    let c1 = exec_b(is, c0, mem, 1)->0;
    lemma_s_bc(is, c1, mem, Cond::Hs, pd);
    let c2 = exec_b(is, c1, mem, 1)->0;
    lemma_then(is, c, c0, c1, mem, n0, 1);
    lemma_then(is, c, c1, c2, mem, n0 + 1, 1);
    if cb + j >= e {
        return ((n0 + 2) as nat, c2, j);
    }
    lemma_at(is, b, body, 2);
    lemma_at(is, b, body, 3);
    lemma_s_cmpreg(is, c2, mem, 15, 1);
    let c3 = exec_b(is, c2, mem, 1)->0;
    lemma_s_bc(is, c3, mem, Cond::Hs, pd);
    let c4 = exec_b(is, c3, mem, 1)->0;
    lemma_then(is, c, c2, c3, mem, n0 + 2, 1);
    lemma_then(is, c, c3, c4, mem, n0 + 3, 1);
    lemma_at(is, b, body, 4);
    lemma_at(is, b, body, 5);
    lemma_at(is, b, body, 6);
    lemma_s_ldrb(is, c4, mem, 9, 15);
    let c5 = exec_b(is, c4, mem, 1)->0;
    lemma_then(is, c, c4, c5, mem, n0 + 4, 1);
    lemma_s_cmp9(is, c5, mem, kb[j] as u32);
    let c6 = exec_b(is, c5, mem, 1)->0;
    lemma_then(is, c, c5, c6, mem, n0 + 5, 1);
    lemma_s_bc(is, c6, mem, Cond::Ne, pd);
    let c7 = exec_b(is, c6, mem, 1)->0;
    lemma_then(is, c, c6, c7, mem, n0 + 6, 1);
    assert(kept915(c7, c));
    if s[cb + j] != kb[j] {
        return ((n0 + 7) as nat, c7, j);
    }
    if j + 1 == kb.len() {
        assert(rest.len() == 0);
        return ((n0 + 7) as nat, c7, j);
    }
    let (k, d, jm) = lemma_kchk_run(is, c7, mem, b + 7, kb, j + 1, p0, cb);
    lemma_then(is, c, c7, d, mem, (n0 + 7) as nat, k);
    assert(key_there(s, cb, e, kb, j) == key_there(s, cb, e, kb, j + 1));
    ((n0 + 7 + k) as nat, d, jm)
}

/// The pad of unit `jm` ([`pads_insns`]): the cursor back on the key's
/// first unit, then to `next`.
proof fn lemma_pad_run(is: Seq<Insn>, c: Bm, mem: BMem, p0: int, n: int, jm: int, next: int, cb: int) -> (r: (nat, Bm))
    requires
        at_code(is, p0, pads_insns(p0, n, 0, next)),
        0 <= jm < n <= 4,
        c.m.pc == kpad(p0, jm),
        regs_ok(c.m),
        0 <= cb,
        c.m.x[15] == cb + jm,
        0 <= p0,
        place(p0 + 2 * n - 1),
        place(next),
    ensures
        exec_b(is, c, mem, r.0) == Some(r.1),
        r.0 >= 1,
        kept915(r.1, c),
        r.1.m.x[15] == cb,
        r.1.m.pc == next,
{
    lemma_pads_at(is, p0, n, 0, jm, next);
    if jm == 0 {
        lemma_s_b(is, c, mem, next);
        let c1 = exec_b(is, c, mem, 1)->0;
        return (1, c1);
    }
    lemma_s_subimm(is, c, mem, 15, 15, jm as u32);
    let c1 = exec_b(is, c, mem, 1)->0;
    lemma_s_b(is, c1, mem, next);
    let c2 = exec_b(is, c1, mem, 1)->0;
    lemma_then(is, c, c1, c2, mem, 1, 1);
    (2, c2)
}

/// The pad of unit `jm` is at its address.
proof fn lemma_pads_at(is: Seq<Insn>, p0: int, n: int, j: int, jm: int, next: int)
    requires
        at_code(is, kpad(p0, j), pads_insns(p0, n, j, next)),
        0 <= j <= jm < n,
    ensures
        jm == 0 ==> is[p0] == b_to(p0, next),
        jm > 0 ==> is[kpad(p0, jm)] == (Insn::SubImm { d: 15, n: 15, imm: jm as u32 }) && is[kpad(p0, jm) + 1] == b_to(
            kpad(p0, jm) + 1,
            next,
        ),
        0 <= kpad(p0, jm) < is.len(),
        jm > 0 ==> kpad(p0, jm) + 1 < is.len(),
    decreases jm - j,
{
    let t = pads_insns(p0, n, j, next);
    if j == 0 {
        let h = seq![b_to(p0, next)];
        assert(t == h + pads_insns(p0, n, 1, next));
        lemma_at_code_split(is, p0, h, pads_insns(p0, n, 1, next));
        lemma_at(is, p0, h, 0);
        if jm > 0 {
            lemma_pads_at(is, p0, n, 1, jm, next);
        } else {
            lemma_pads_len(p0, n, 1, next);
        }
    } else {
        let h = seq![Insn::SubImm { d: 15, n: 15, imm: j as u32 }, b_to(kpad(p0, j) + 1, next)];
        assert(t == h + pads_insns(p0, n, j + 1, next));
        lemma_at_code_split(is, kpad(p0, j), h, pads_insns(p0, n, j + 1, next));
        lemma_at(is, kpad(p0, j), h, 0);
        lemma_at(is, kpad(p0, j), h, 1);
        if jm > j {
            lemma_pads_at(is, p0, n, j + 1, jm, next);
        }
    }
}

/// A key's run at `a` ([`key_insns`]) with the cursor x15 at `cb`: where
/// the key is there and ends by the group's end, its class's trie from the
/// position, the cursor past the key; else to `next`, the cursor kept.
proof fn lemma_key_run(
    is: Seq<Insn>,
    c: Bm,
    mem: BMem,
    a: int,
    kb: Seq<u8>,
    cs: Seq<Seq<u8>>,
    next: int,
    back: int,
    fin: int,
    cb: int,
) -> (r: (nat, Bm))
    requires
        at_code(is, a, key_insns(a, kb, cs, next, back, fin)),
        1 <= kb.len() <= 4,
        tw(cs, 0),
        c.m.pc == a,
        regs_ok(c.m),
        c.m.x[1] == mem.subj.len(),
        c.m.x[1] < 0x8000_0000_0000_0000,
        0 <= cb,
        c.m.x[15] == cb,
        cb <= c.m.x[14] <= c.m.x[1],
        0 <= c.m.x[2] <= c.m.x[1],
        0 <= a,
        place(a + key_len(kb, cs)),
        place(back),
        place(fin),
        place(next),
    ensures
        exec_b(is, c, mem, r.0) == Some(r.1),
        r.0 >= 1,
        regs_ok(r.1.m),
        forall|q: int| 0 <= q < 32 && q != 2 && q != 9 && q != 15 ==> #[trigger] r.1.m.x[q] == c.m.x[q],
        r.1.blk == c.blk && r.1.fr == c.fr,
        cb + kb.len() <= c.m.x[14] && literal_spec(mem.subj, cb, kb) ==> r.1.m.x[15] == cb + kb.len() && r.1.m.pc == match tri_ans(
            cs,
            mem.subj,
            c.m.x[2],
            0,
        ) {
            Some(_) => fin,
            None => back,
        } && (tri_ans(cs, mem.subj, c.m.x[2], 0) matches Some(x) ==> r.1.m.x[2] == x),
        !(cb + kb.len() <= c.m.x[14] && literal_spec(mem.subj, cb, kb)) ==> r.1.m.x[15] == cb && r.1.m.pc == next && r.1.m.x[2]
            == c.m.x[2],
{
    let s = mem.subj;
    let n = kb.len() as int;
    let t = a + 8 * n;
    let p0 = t + tri_len(cs, 0);
    let ck = kchk_insns(a, kb, 0, p0);
    let ad = seq![Insn::AddImm { d: 15, n: 15, imm: 1 }];
    let tr = tri_insns(t, cs, 0, back, fin);
    let pd = pads_insns(p0, n, 0, next);
    lemma_kchk_len(a, kb, 0, p0);
    lemma_tri_len(t, cs, 0, back, fin);
    lemma_pads_len(p0, n, 0, next);
    assert(key_insns(a, kb, cs, next, back, fin) == ck + ad + tr + pd);
    lemma_at_code_split(is, a, ck + ad + tr, pd);
    lemma_at_code_split(is, a, ck + ad, tr);
    lemma_at_code_split(is, a, ck, ad);
    reveal(literal_spec);
    assert(key_there(s, cb, c.m.x[14], kb, 0) == (cb + n <= c.m.x[14] && literal_spec(s, cb, kb))) by {
        if key_there(s, cb, c.m.x[14], kb, 0) {
            assert(s.subrange(cb, cb + n) =~= kb);
        }
        if cb + n <= c.m.x[14] && literal_spec(s, cb, kb) {
            assert forall|i: int| 0 <= i < n implies s[cb + i] == #[trigger] kb[i] by {
                assert(s.subrange(cb, cb + n)[i] == s[cb + i]);
            }
        }
    }
    let (k1, c1, jm) = lemma_kchk_run(is, c, mem, a, kb, 0, p0, cb);
    if !key_there(s, cb, c.m.x[14], kb, 0) {
        let (k2, c2) = lemma_pad_run(is, c1, mem, p0, n, jm, next, cb);
        lemma_then(is, c, c1, c2, mem, k1, k2);
        return ((k1 + k2) as nat, c2);
    }
    lemma_at(is, a + ck.len(), ad, 0);
    lemma_s_addimm(is, c1, mem, 15, 15, 1);
    let c2 = exec_b(is, c1, mem, 1)->0;
    vstd::arithmetic::div_mod::lemma_small_mod((cb + n) as nat, m64() as nat);
    lemma_then(is, c, c1, c2, mem, k1, 1);
    assert(c2.m.pc == t && c2.m.x[15] == cb + n);
    let (k3, c3) = lemma_tri_run(is, c2, mem, t, cs, 0, back, fin);
    lemma_then(is, c, c2, c3, mem, k1 + 1, k3);
    ((k1 + 1 + k3) as nat, c3)
}

/// The keys from `i` at `a` ([`keys_insns`]) with the cursor x15 at `cb`
/// and the group's end in x14: the first key there ([`key_at`]), its
/// class's trie from the position, the cursor past the key; with none,
/// the bail exit.
proof fn lemma_keys_run(
    is: Seq<Insn>,
    c: Bm,
    mem: BMem,
    a: int,
    tk: bool,
    ks: Seq<u32>,
    kes: Seq<Seq<u8>>,
    cls: Seq<Seq<Seq<u8>>>,
    i: int,
    back: int,
    fin: int,
    bail: int,
    cb: int,
) -> (r: (nat, Bm))
    requires
        at_code(is, a, keys_insns(a, kes, cls, i, back, fin, bail)),
        0 <= i <= ks.len(),
        kes.len() == ks.len() && cls.len() == ks.len(),
        forall|m: int| 0 <= m < ks.len() ==> ckey(#[trigger] ks[m], tk),
        forall|m: int| 0 <= m < ks.len() ==> #[trigger] kes[m] == encode_scalar(ks[m]),
        forall|m: int| 0 <= m < ks.len() ==> #[trigger] cls[m] == encs(kclass(ks[m], tk)),
        c.m.pc == a,
        regs_ok(c.m),
        c.m.x[1] == mem.subj.len(),
        c.m.x[1] < 0x8000_0000_0000_0000,
        0 <= cb,
        c.m.x[15] == cb,
        cb <= c.m.x[14] <= c.m.x[1],
        0 <= c.m.x[2] <= c.m.x[1],
        0 <= a,
        place(a + keys_len(kes, cls, i)),
        place(back),
        place(fin),
        place(bail),
    ensures
        exec_b(is, c, mem, r.0) == Some(r.1),
        r.0 >= 1,
        regs_ok(r.1.m),
        forall|q: int| 0 <= q < 32 && q != 2 && q != 9 && q != 15 ==> #[trigger] r.1.m.x[q] == c.m.x[q],
        r.1.blk == c.blk && r.1.fr == c.fr,
        match key_at(ks, mem.subj, cb, c.m.x[14], i) {
            None => r.1.m.pc == bail,
            Some(m) => r.1.m.x[15] == cb + encode_scalar(ks[m]).len() && r.1.m.pc == match mem_at(
                kclass(ks[m], tk),
                mem.subj,
                c.m.x[2],
                0,
            ) {
                Some(_) => fin,
                None => back,
            } && (mem_at(kclass(ks[m], tk), mem.subj, c.m.x[2], 0) matches Some(x) ==> r.1.m.x[2] == x),
        },
    decreases ks.len() - i,
{
    lemma_keys_len(kes, cls, i);
    if i >= ks.len() {
        lemma_at(is, a, seq![b_to(a, bail)], 0);
        lemma_s_b(is, c, mem, bail);
        return (1, exec_b(is, c, mem, 1)->0);
    }
    let kb = kes[i];
    let cs = cls[i];
    let next = a + key_len(kb, cs);
    let kt = key_insns(a, kb, cs, next, back, fin);
    lemma_key_len(a, kb, cs, next, back, fin);
    lemma_keys_len(kes, cls, i + 1);
    lemma_at_code_split(is, a, kt, keys_insns(next, kes, cls, i + 1, back, fin, bail));
    assert(ckey(ks[i], tk));
    lemma_ckey(ks[i], tk);
    lemma_tri_mem(kclass(ks[i], tk), mem.subj, c.m.x[2]);
    let (k1, c1) = lemma_key_run(is, c, mem, a, kb, cs, next, back, fin, cb);
    if cb + kb.len() <= c.m.x[14] && literal_spec(mem.subj, cb, kb) {
        return (k1, c1);
    }
    let (k2, c2) = lemma_keys_run(is, c1, mem, next, tk, ks, kes, cls, i + 1, back, fin, bail, cb);
    lemma_then(is, c, c1, c2, mem, k1, k2);
    ((k1 + k2) as nat, c2)
}

/// [`key_insns`]' length.
proof fn lemma_key_len(a: int, kb: Seq<u8>, cs: Seq<Seq<u8>>, next: int, back: int, fin: int)
    requires
        1 <= kb.len(),
    ensures
        key_insns(a, kb, cs, next, back, fin).len() == key_len(kb, cs),
        key_len(kb, cs) >= 1,
{
    let n = kb.len() as int;
    let t = a + 8 * n;
    let p0 = t + tri_len(cs, 0);
    lemma_kchk_len(a, kb, 0, p0);
    lemma_tri_len(t, cs, 0, back, fin);
    lemma_pads_len(p0, n, 0, next);
}

/// [`keys_insns`]' length.
proof fn lemma_keys_len(kes: Seq<Seq<u8>>, cls: Seq<Seq<Seq<u8>>>, i: int)
    ensures
        keys_len(kes, cls, i) >= 1,
    decreases kes.len() - i,
{
    if !(i < 0 || i >= kes.len() || i >= cls.len()) {
        lemma_keys_len(kes, cls, i + 1);
        lemma_tri_len(0, cls[i], 0, 0, 0);
    }
}

// ---- The loop: BT-ref-iU's, with the wide block at its bail ----

/// The words the Turkish compare adds to the loop's bail check
/// (BT-ref-tk): four, or none.
pub(crate) open spec fn tko(tk: bool) -> int {
    if tk {
        4
    } else {
        0
    }
}

/// The bail check of BT-ref-iU's loop at `a` (`btsim::refi_bail_insns`)
/// but that a group unit at or above 0x80 goes to the wide block at `w`,
/// and under Turkish casing `tk` (BT-ref-tk) so do `I` and `i`
/// ([`tk_unit`]): four words after the first branch, the rest four on.
pub(crate) open spec fn refw_bail_insns(a: int, w: int, tk: bool) -> Seq<Insn> {
    bail_hd(a, w) + bail_tk(a, w, tk) + bail_tl(a + tko(tk))
}

/// The bail check's first three words at `a`: the group's unit, to the
/// wide block at `w` at or above 0x80.
pub(crate) open spec fn bail_hd(a: int, w: int) -> Seq<Insn> {
    seq![Insn::LdrbSubject { t: 9, m: 15 }, Insn::CmpImm { n: 9, imm: 0x80 }, bc(a + 2, Cond::Hs, w)]
}

/// The Turkish words of the bail check at `a` (BT-ref-tk): `I` and `i`
/// to the wide block at `w` too.
pub(crate) open spec fn bail_tk(a: int, w: int, tk: bool) -> Seq<Insn> {
    if tk {
        seq![
            Insn::CmpImm { n: 9, imm: 0x49 },
            bc(a + 4, Cond::Eq, w),
            Insn::CmpImm { n: 9, imm: 0x69 },
            bc(a + 6, Cond::Eq, w),
        ]
    } else {
        seq![]
    }
}

/// The bail check's last twelve words, `a` its start but for the Turkish
/// words: the subject's unit on to the compare below 0x80, else the
/// group's unit again to the bail exit at `K`, `k`, `S` and `s`.
pub(crate) open spec fn bail_tl(a: int) -> Seq<Insn> {
    seq![
        Insn::LdrbSubject { t: 9, m: 2 },
        Insn::CmpImm { n: 9, imm: 0x80 },
        bc(a + 5, Cond::Lo, a + 15),
        Insn::LdrbSubject { t: 9, m: 15 },
        Insn::CmpImm { n: 9, imm: 0x4b },
        bc(a + 8, Cond::Eq, b3_pc()),
        Insn::CmpImm { n: 9, imm: 0x6b },
        bc(a + 10, Cond::Eq, b3_pc()),
        Insn::CmpImm { n: 9, imm: 0x53 },
        bc(a + 12, Cond::Eq, b3_pc()),
        Insn::CmpImm { n: 9, imm: 0x73 },
        bc(a + 14, Cond::Eq, b3_pc()),
    ]
}

/// The bail check's parts are where [`refw_bail_insns`] puts them.
proof fn lemma_bail_split(is: Seq<Insn>, a: int, w: int, tk: bool)
    requires
        at_code(is, a, refw_bail_insns(a, w, tk)),
    ensures
        at_code(is, a, bail_hd(a, w)),
        at_code(is, a + 3, bail_tk(a, w, tk)),
        at_code(is, a + 3 + tko(tk), bail_tl(a + tko(tk))),
        bail_tk(a, w, tk).len() == tko(tk),
        refw_bail_insns(a, w, tk).len() == 15 + tko(tk),
{
    let h = bail_hd(a, w);
    let t = bail_tk(a, w, tk);
    let r = bail_tl(a + tko(tk));
    lemma_at_code_split(is, a, h + t, r);
    lemma_at_code_split(is, a, h, t);
}

/// The loop's bounds at `lp` (`btsim::refi_head_insns` with the bail
/// class), the cursor at the span's end to `lp + 32`, four on under
/// Turkish casing.
pub(crate) open spec fn refw_hd6(lp: int, l: BtLay, tk: bool) -> Seq<Insn> {
    seq![
        Insn::CmpReg { n: 15, m: 14 },
        bc(lp + 1, Cond::Hs, lp + 32 + tko(tk)),
        Insn::CmpX2X1,
        bc(lp + 3, Cond::Hs, l.back),
        Insn::CmpReg { n: 15, m: 1 },
        bc(lp + 5, Cond::Hs, l.back),
    ]
}

/// Where the wide loop at `lp` puts its keys.
pub(crate) open spec fn refw_kp(lp: int, tk: bool) -> int {
    lp + 33 + tko(tk)
}

/// The wide loop at `lp`: BT-ref-iU's (`btsim::refi_loop_insns` with the
/// bail class) with [`refw_bail_insns`], its end at `lp + 32` (four on
/// under Turkish casing), then the wide block: the keys
/// ([`keys_insns`]), each to its class's trie and back to the head, to
/// the backtrack routine where no member is there, and to the bail exit
/// where no key is.
pub(crate) open spec fn refw_loop_insns(lp: int, l: BtLay, tk: bool, kes: Seq<Seq<u8>>, cls: Seq<Seq<Seq<u8>>>) -> Seq<
    Insn,
> {
    refw_head33(lp, l, refw_kp(lp, tk) + keys_len(kes, cls, 0), tk) + keys_insns(
        refw_kp(lp, tk),
        kes,
        cls,
        0,
        l.back,
        lp,
        b3_pc(),
    )
}

/// `ldrb wT, [x5, xT]` (`t` 10 or 11) inside the fold table.
proof fn lemma_s_fold(is: Seq<Insn>, c: Bm, mem: BMem, t: u32)
    requires
        0 <= c.m.pc < is.len(),
        t == 10 || t == 11,
        is[c.m.pc] == (Insn::LdrbTable { t, b: 5 }),
        FOLD <= c.m.x[t as int] < FOLD + 256,
        mem.fold.len() == 256,
    ensures
        exec_b(is, c, mem, 1) == Some(
            Bm {
                m: Mach { x: c.m.x.update(t as int, mem.fold[c.m.x[t as int] - FOLD] as int), pc: c.m.pc + 1, ..c.m },
                ..c
            },
        ),
{
    lemma_s(is, c, mem, Insn::LdrbTable { t, b: 5 });
    vstd::arithmetic::div_mod::lemma_small_mod(mem.fold[c.m.x[t as int] - FOLD] as nat, 256nat);
}

/// `cmp w10, w11` of two bytes.
proof fn lemma_s_cmpw(is: Seq<Insn>, c: Bm, mem: BMem)
    requires
        0 <= c.m.pc < is.len(),
        is[c.m.pc] == Insn::CmpW10W11,
        0 <= c.m.x[10] < 256,
        0 <= c.m.x[11] < 256,
    ensures
        exec_b(is, c, mem, 1) == Some(Bm { m: Mach { fa: c.m.x[10], fb: c.m.x[11], pc: c.m.pc + 1, ..c.m }, ..c }),
{
    lemma_s(is, c, mem, Insn::CmpW10W11);
    vstd::arithmetic::div_mod::lemma_small_mod(c.m.x[10] as nat, 0x1_0000_0000nat);
    vstd::arithmetic::div_mod::lemma_small_mod(c.m.x[11] as nat, 0x1_0000_0000nat);
}

/// `add xT, xT, #FOLD` of a byte.
proof fn lemma_s_addfold(is: Seq<Insn>, c: Bm, mem: BMem, t: u32)
    requires
        0 <= c.m.pc < is.len(),
        t == 10 || t == 11,
        is[c.m.pc] == (Insn::AddImm { d: t, n: t, imm: FOLD }),
        0 <= c.m.x[t as int] < 256,
    ensures
        exec_b(is, c, mem, 1) == Some(
            Bm { m: Mach { x: c.m.x.update(t as int, c.m.x[t as int] + FOLD), pc: c.m.pc + 1, ..c.m }, ..c },
        ),
{
    lemma_s_addimm(is, c, mem, t, t, FOLD);
    vstd::arithmetic::div_mod::lemma_small_mod((c.m.x[t as int] + FOLD) as nat, m64() as nat);
}

/// Where the template goes for the compare's answer `w` ([`refw_walk`]):
/// to `end` with the position `x2` where it goes on, to `back` where it
/// fails, to the bail exit where it bails. Stated per answer, so that
/// `end` and `back` need not differ (layer 1's code does not say the
/// backtrack routine is past every template).
pub(crate) open spec fn refw_out(w: Option<Option<int>>, pc: int, x2: int, end: int, back: int) -> bool {
    match w {
        Some(Some(y)) => pc == end && x2 == y,
        Some(None) => pc == back,
        None => pc == b3_pc(),
    }
}

/// The wide loop's code at `lp` ([`refw_loop_insns`]) and what its run
/// needs of the machine.
pub(crate) open spec fn refw_pre(
    is: Seq<Insn>,
    c: Bm,
    mem: BMem,
    lp: int,
    l: BtLay,
    tk: bool,
    ks: Seq<u32>,
    kes: Seq<Seq<u8>>,
    cls: Seq<Seq<Seq<u8>>>,
) -> bool {
    &&& at_code(is, lp, refw_loop_insns(lp, l, tk, kes, cls))
    &&& l.bail
    &&& kes.len() == ks.len() && cls.len() == ks.len()
    &&& forall|m: int| 0 <= m < ks.len() ==> ckey(#[trigger] ks[m], tk)
    &&& forall|m: int| 0 <= m < ks.len() ==> #[trigger] kes[m] == encode_scalar(ks[m])
    &&& forall|m: int| 0 <= m < ks.len() ==> #[trigger] cls[m] == encs(kclass(ks[m], tk))
    &&& regs_ok(c.m)
    &&& place(lp)
    &&& place(refw_end(lp, tk, kes, cls))
    &&& place(l.back)
    &&& b3_pc() < lp
    &&& l.back != lp && l.back != b3_pc()
    &&& mem.fold.len() == 256
    &&& fold_apart(mem.fold)
    &&& c.m.x[1] == mem.subj.len()
    &&& c.m.x[1] < 0x8000_0000_0000_0000
    &&& 0 <= c.m.x[15] <= c.m.x[14] <= c.m.x[1]
    &&& 0 <= c.m.x[2] <= c.m.x[1]
}

/// The template's end past the wide loop at `lp`.
pub(crate) open spec fn refw_end(lp: int, tk: bool, kes: Seq<Seq<u8>>, cls: Seq<Seq<Seq<u8>>>) -> int {
    refw_kp(lp, tk) + keys_len(kes, cls, 0)
}

/// The wide loop's parts are where [`refw_loop_insns`] puts them.
proof fn lemma_loop_split(is: Seq<Insn>, lp: int, l: BtLay, tk: bool, kes: Seq<Seq<u8>>, cls: Seq<Seq<Seq<u8>>>)
    requires
        at_code(is, lp, refw_loop_insns(lp, l, tk, kes, cls)),
    ensures
        at_code(is, lp, refw_hd6(lp, l, tk)),
        at_code(is, lp + 6, refw_bail_insns(lp + 6, refw_kp(lp, tk), tk)),
        at_code(is, lp + 21 + tko(tk), refi_cmp_insns(lp + 21 + tko(tk), lp, l)),
        at_code(is, lp + 32 + tko(tk), seq![b_to(lp + 32 + tko(tk), refw_end(lp, tk, kes, cls))]),
        at_code(is, refw_kp(lp, tk), keys_insns(refw_kp(lp, tk), kes, cls, 0, l.back, lp, b3_pc())),
        refw_bail_insns(lp + 6, refw_kp(lp, tk), tk).len() == 15 + tko(tk),
{
    let o = tko(tk);
    let hd = refw_hd6(lp, l, tk);
    let bl = refw_bail_insns(lp + 6, refw_kp(lp, tk), tk);
    let cm = refi_cmp_insns(lp + 21 + o, lp, l);
    let jb = seq![b_to(lp + 32 + o, refw_end(lp, tk, kes, cls))];
    let kz = keys_insns(refw_kp(lp, tk), kes, cls, 0, l.back, lp, b3_pc());
    assert(bl.len() == 15 + o);
    assert(refw_loop_insns(lp, l, tk, kes, cls) == hd + bl + cm + jb + kz);
    lemma_at_code_split(is, lp, hd + bl + cm + jb, kz);
    lemma_at_code_split(is, lp, hd + bl + cm, jb);
    lemma_at_code_split(is, lp, hd + bl, cm);
    lemma_at_code_split(is, lp, hd, bl);
}

/// The compare's step ([`refw_walk`]) over the subject as both texts, case
/// by case.
proof fn lemma_walk_cases(t: Seq<u8>, tk: bool, ks: Seq<u32>, s: Seq<u8>, pos: int, b: int, e: int)
    requires
        0 <= b,
        e <= s.len(),
        0 <= pos,
        forall|m: int| 0 <= m < ks.len() ==> ckey(#[trigger] ks[m], tk),
    ensures
        b >= e ==> refw_walk(t, tk, ks, s, s, pos, b, e) == Some(Some(pos)),
        b < e && pos >= s.len() ==> refw_walk(t, tk, ks, s, s, pos, b, e) == Some(None::<int>),
        b < e && pos < s.len() && s[b] < 0x80 && !tk_unit(tk, s[b]) && s[pos] >= 0x80 ==> refw_walk(
            t,
            tk,
            ks,
            s,
            s,
            pos,
            b,
            e,
        ) == if kkss(s[b] as int) {
            None::<Option<int>>
        } else {
            Some(None)
        },
        b < e && pos < s.len() && s[b] < 0x80 && !tk_unit(tk, s[b]) && s[pos] < 0x80 ==> refw_walk(
            t,
            tk,
            ks,
            s,
            s,
            pos,
            b,
            e,
        ) == if lower_unit_spec(t, s[pos] as u32) == lower_unit_spec(t, s[b] as u32) {
            refw_walk(t, tk, ks, s, s, pos + 1, b + 1, e)
        } else {
            Some(None)
        },
        b < e && pos < s.len() && (s[b] >= 0x80 || tk_unit(tk, s[b])) ==> refw_walk(t, tk, ks, s, s, pos, b, e)
            == match key_at(ks, s, b, e, 0) {
            None => None,
            Some(i) => match mem_at(kclass(ks[i], tk), s, pos, 0) {
                None => Some(None),
                Some(p2) => refw_walk(t, tk, ks, s, s, p2, b + encode_scalar(ks[i]).len(), e),
            },
        },
{
    lemma_key_at(ks, s, b, e, 0);
    if let Some(i) = key_at(ks, s, b, e, 0) {
        lemma_ckey(ks[i], tk);
    }
}

/// The loop's bounds from its head: the cursor at the span's end to the
/// template's end, the position at the window's end to the backtrack
/// routine, else on to the bail check with the registers kept.
proof fn lemma_turn_head(
    is: Seq<Insn>,
    c: Bm,
    mem: BMem,
    lp: int,
    l: BtLay,
    tk: bool,
    kes: Seq<Seq<u8>>,
    cls: Seq<Seq<Seq<u8>>>,
) -> (r: (nat, Bm))
    requires
        at_code(is, lp, refw_loop_insns(lp, l, tk, kes, cls)),
        l.bail,
        c.m.pc == lp,
        regs_ok(c.m),
        place(lp),
        place(refw_end(lp, tk, kes, cls)),
        place(l.back),
        c.m.x[1] == mem.subj.len(),
        0 <= c.m.x[15] <= c.m.x[14] <= c.m.x[1],
        0 <= c.m.x[2] <= c.m.x[1],
    ensures
        r.0 >= 1,
        exec_b(is, c, mem, r.0) == Some(r.1),
        r.1.m.x == c.m.x,
        r.1.blk == c.blk && r.1.fr == c.fr,
        regs_ok(r.1.m),
        r.1.m.pc == if c.m.x[15] >= c.m.x[14] {
            refw_end(lp, tk, kes, cls)
        } else if c.m.x[2] >= c.m.x[1] {
            l.back
        } else {
            lp + 6
        },
{
    lemma_loop_split(is, lp, l, tk, kes, cls);
    lemma_keys_len(kes, cls, 0);
    let o = tko(tk);
    let hd = refw_hd6(lp, l, tk);
    let jb = seq![b_to(lp + 32 + o, refw_end(lp, tk, kes, cls))];
    let x = c.m.x;
    lemma_at(is, lp, hd, 0);
    lemma_at(is, lp, hd, 1);
    lemma_s_cmpreg(is, c, mem, 15, 14);
    let c1 = exec_b(is, c, mem, 1)->0;
    lemma_s_bc(is, c1, mem, Cond::Hs, lp + 32 + o);
    let c2 = exec_b(is, c1, mem, 1)->0;
    lemma_then(is, c, c1, c2, mem, 1, 1);
    if x[15] >= x[14] {
        lemma_at(is, lp + 32 + o, jb, 0);
        lemma_s_b(is, c2, mem, refw_end(lp, tk, kes, cls));
        let c3 = exec_b(is, c2, mem, 1)->0;
        lemma_then(is, c, c2, c3, mem, 2, 1);
        return (3, c3);
    }
    lemma_at(is, lp, hd, 2);
    lemma_at(is, lp, hd, 3);
    lemma_s_cmp21(is, c2, mem);
    let c3 = exec_b(is, c2, mem, 1)->0;
    lemma_s_bc(is, c3, mem, Cond::Hs, l.back);
    let c4 = exec_b(is, c3, mem, 1)->0;
    lemma_then(is, c, c2, c3, mem, 2, 1);
    lemma_then(is, c, c3, c4, mem, 3, 1);
    if x[2] >= x[1] {
        return (4, c4);
    }
    lemma_at(is, lp, hd, 4);
    lemma_at(is, lp, hd, 5);
    lemma_s_cmpreg(is, c4, mem, 15, 1);
    let c5 = exec_b(is, c4, mem, 1)->0;
    lemma_s_bc(is, c5, mem, Cond::Hs, l.back);
    let c6 = exec_b(is, c5, mem, 1)->0;
    lemma_then(is, c, c4, c5, mem, 4, 1);
    lemma_then(is, c, c5, c6, mem, 5, 1);
    (6, c6)
}

/// The bail check and the compare of a group unit below 0x80 from
/// `lp + 6`: the bail exit at a subject's unit at or above 0x80 against
/// `K`, `k`, `S` or `s`; the backtrack routine where their folds differ
/// (a unit at or above 0x80 folds apart from one below it, #1440); else
/// the head with both one on.
#[verifier::spinoff_prover]
proof fn lemma_turn_ascii(
    is: Seq<Insn>,
    c: Bm,
    mem: BMem,
    lp: int,
    l: BtLay,
    tk: bool,
    kes: Seq<Seq<u8>>,
    cls: Seq<Seq<Seq<u8>>>,
) -> (r: (nat, Bm))
    requires
        at_code(is, lp, refw_loop_insns(lp, l, tk, kes, cls)),
        l.bail,
        c.m.pc == lp + 6,
        regs_ok(c.m),
        place(lp),
        place(refw_end(lp, tk, kes, cls)),
        place(l.back),
        b3_pc() < lp,
        l.back != lp,
        mem.fold.len() == 256,
        fold_apart(mem.fold),
        c.m.x[1] == mem.subj.len(),
        c.m.x[1] < 0x8000_0000_0000_0000,
        0 <= c.m.x[15] < c.m.x[14] <= c.m.x[1],
        0 <= c.m.x[2] < c.m.x[1],
        mem.subj[c.m.x[15]] < 0x80,
        !tk_unit(tk, mem.subj[c.m.x[15]]),
    ensures
        r.0 >= 1,
        exec_b(is, c, mem, r.0) == Some(r.1),
        kept_ref(r.1, c),
        r.1.m.x[14] == c.m.x[14],
        ({
            let ua = mem.subj[c.m.x[2]];
            let ub = mem.subj[c.m.x[15]];
            r.1.m.pc == if ua >= 0x80 && kkss(ub as int) {
                b3_pc()
            } else if ua >= 0x80 || mem.fold[ua as int] != mem.fold[ub as int] {
                l.back
            } else {
                lp
            }
        }),
        r.1.m.pc == lp ==> r.1.m.x[2] == c.m.x[2] + 1 && r.1.m.x[15] == c.m.x[15] + 1,
{
    lemma_loop_split(is, lp, l, tk, kes, cls);
    lemma_keys_len(kes, cls, 0);
    let o = tko(tk);
    let a = lp + 6;
    let kp = refw_kp(lp, tk);
    lemma_bail_split(is, a, kp, tk);
    let bh = bail_hd(a, kp);
    let bt = bail_tk(a, kp, tk);
    let tl = bail_tl(a + o);
    let x = c.m.x;
    let s = mem.subj;
    let ua = s[x[2]];
    let ub = s[x[15]];
    lemma_at(is, a, bh, 0);
    lemma_at(is, a, bh, 1);
    lemma_at(is, a, bh, 2);
    lemma_s_ldrb(is, c, mem, 9, 15);
    let d1 = exec_b(is, c, mem, 1)->0;
    lemma_s_cmp9(is, d1, mem, 0x80);
    let d2 = exec_b(is, d1, mem, 1)->0;
    lemma_s_bc(is, d2, mem, Cond::Hs, kp);
    let d3 = exec_b(is, d2, mem, 1)->0;
    lemma_then(is, c, d1, d2, mem, 1, 1);
    lemma_then(is, c, d2, d3, mem, 2, 1);
    // BT-ref-tk: past `I` and `i`'s compares, neither of them.
    let mut k3: nat = 3;
    let mut e3 = d3;
    if tk {
        lemma_at(is, a + 3, bt, 0);
        lemma_at(is, a + 3, bt, 1);
        lemma_at(is, a + 3, bt, 2);
        lemma_at(is, a + 3, bt, 3);
        lemma_s_cmp9(is, d3, mem, 0x49);
        let t1 = exec_b(is, d3, mem, 1)->0;
        lemma_s_bc(is, t1, mem, Cond::Eq, kp);
        let t2 = exec_b(is, t1, mem, 1)->0;
        lemma_s_cmp9(is, t2, mem, 0x69);
        let t3 = exec_b(is, t2, mem, 1)->0;
        lemma_s_bc(is, t3, mem, Cond::Eq, kp);
        let t4 = exec_b(is, t3, mem, 1)->0;
        lemma_then(is, c, d3, t1, mem, 3, 1);
        lemma_then(is, c, t1, t2, mem, 4, 1);
        lemma_then(is, c, t2, t3, mem, 5, 1);
        lemma_then(is, c, t3, t4, mem, 6, 1);
        k3 = 7;
        e3 = t4;
    }
    assert(exec_b(is, c, mem, k3) == Some(e3));
    assert(e3.m.pc == a + 3 + o && e3.m.x == d3.m.x && e3.blk == c.blk && e3.fr == c.fr && regs_ok(e3.m));
    let b0 = a + 3 + o;
    lemma_at(is, b0, tl, 0);
    lemma_at(is, b0, tl, 1);
    lemma_at(is, b0, tl, 2);
    lemma_s_ldrb(is, e3, mem, 9, 2);
    let d4 = exec_b(is, e3, mem, 1)->0;
    lemma_s_cmp9(is, d4, mem, 0x80);
    let d5 = exec_b(is, d4, mem, 1)->0;
    lemma_s_bc(is, d5, mem, Cond::Lo, a + o + 15);
    let d6 = exec_b(is, d5, mem, 1)->0;
    lemma_then(is, c, e3, d4, mem, k3, 1);
    lemma_then(is, c, d4, d5, mem, k3 + 1, 1);
    lemma_then(is, c, d5, d6, mem, k3 + 2, 1);
    let mut k: nat = k3 + 3;
    let mut ck = d6;
    if ua >= 0x80 {
        let (j, e) = lemma_turn_kkss(is, d6, mem, a + o, lp + o);
        lemma_then(is, c, d6, e, mem, k3 + 3, j);
        if kkss(ub as int) {
            return ((k3 + 3 + j) as nat, e);
        }
        k = (k3 + 3 + j) as nat;
        ck = e;
    }
    assert(exec_b(is, c, mem, k) == Some(ck));
    assert(ck.m.pc == lp + 21 + o && ck.m.x[2] == x[2] && ck.m.x[15] == x[15] && ck.m.x[14] == x[14]);
    assert(kept_ref(ck, c));
    let (j, e) = lemma_turn_cmp(is, ck, mem, lp, l, o);
    lemma_then(is, c, ck, e, mem, k, j);
    ((k + j) as nat, e)
}

/// [`lemma_turn_ascii`]'s compare at `lp + 21 + o`, of a subject's unit
/// below 0x80: the backtrack routine where the two units' folds differ,
/// else the head at `lp` with both one on.
#[verifier::spinoff_prover]
proof fn lemma_turn_cmp(is: Seq<Insn>, ck: Bm, mem: BMem, lp: int, l: BtLay, o: int) -> (r: (nat, Bm))
    requires
        at_code(is, lp + 21 + o, refi_cmp_insns(lp + 21 + o, lp, l)),
        ck.m.pc == lp + 21 + o,
        regs_ok(ck.m),
        0 <= o,
        place(lp),
        place(lp + 33 + o),
        place(l.back),
        l.back != lp,
        mem.fold.len() == 256,
        fold_apart(mem.fold),
        ck.m.x[1] == mem.subj.len(),
        ck.m.x[1] < 0x8000_0000_0000_0000,
        0 <= ck.m.x[15] < ck.m.x[14] <= ck.m.x[1],
        0 <= ck.m.x[2] < ck.m.x[1],
        mem.subj[ck.m.x[15]] < 0x80,
    ensures
        r.0 >= 1,
        exec_b(is, ck, mem, r.0) == Some(r.1),
        kept_ref(r.1, ck),
        r.1.m.x[14] == ck.m.x[14],
        ({
            let ua = mem.subj[ck.m.x[2]];
            let ub = mem.subj[ck.m.x[15]];
            r.1.m.pc == if ua >= 0x80 || mem.fold[ua as int] != mem.fold[ub as int] {
                l.back
            } else {
                lp
            }
        }),
        r.1.m.pc == lp ==> r.1.m.x[2] == ck.m.x[2] + 1 && r.1.m.x[15] == ck.m.x[15] + 1,
{
    let cm = refi_cmp_insns(lp + 21 + o, lp, l);
    let x = ck.m.x;
    let s = mem.subj;
    let ua = s[x[2]];
    let ub = s[x[15]];
    let b = lp + 21 + o;
    lemma_at(is, b, cm, 0);
    lemma_at(is, b, cm, 1);
    lemma_at(is, b, cm, 2);
    lemma_at(is, b, cm, 3);
    lemma_at(is, b, cm, 4);
    lemma_at(is, b, cm, 5);
    lemma_s_ldrb(is, ck, mem, 10, 2);
    let c7 = exec_b(is, ck, mem, 1)->0;
    lemma_s_ldrb(is, c7, mem, 11, 15);
    let c8 = exec_b(is, c7, mem, 1)->0;
    lemma_s_addfold(is, c8, mem, 10);
    let c9 = exec_b(is, c8, mem, 1)->0;
    lemma_s_fold(is, c9, mem, 10);
    let c10 = exec_b(is, c9, mem, 1)->0;
    lemma_s_addfold(is, c10, mem, 11);
    let c11 = exec_b(is, c10, mem, 1)->0;
    lemma_s_fold(is, c11, mem, 11);
    let c12 = exec_b(is, c11, mem, 1)->0;
    assert(c12.m.x[11] == mem.fold[ub as int] as int && c12.m.x[10] == mem.fold[ua as int] as int);
    lemma_then(is, ck, c7, c8, mem, 1, 1);
    lemma_then(is, ck, c8, c9, mem, 2, 1);
    lemma_then(is, ck, c9, c10, mem, 3, 1);
    lemma_then(is, ck, c10, c11, mem, 4, 1);
    lemma_then(is, ck, c11, c12, mem, 5, 1);
    lemma_at(is, b, cm, 6);
    lemma_at(is, b, cm, 7);
    lemma_s_cmpw(is, c12, mem);
    let c13 = exec_b(is, c12, mem, 1)->0;
    lemma_s_bc(is, c13, mem, Cond::Ne, l.back);
    let c14 = exec_b(is, c13, mem, 1)->0;
    lemma_then(is, ck, c12, c13, mem, 6, 1);
    lemma_then(is, ck, c13, c14, mem, 7, 1);
    assert((mem.fold[ua as int] < 0x80) == (ua < 0x80));
    assert((mem.fold[ub as int] < 0x80) == (ub < 0x80));
    if mem.fold[ua as int] != mem.fold[ub as int] {
        return (8, c14);
    }
    lemma_at(is, b, cm, 8);
    lemma_at(is, b, cm, 9);
    lemma_at(is, b, cm, 10);
    lemma_s_add2(is, c14, mem);
    let c15 = exec_b(is, c14, mem, 1)->0;
    lemma_s_addimm(is, c15, mem, 15, 15, 1);
    let c16 = exec_b(is, c15, mem, 1)->0;
    vstd::arithmetic::div_mod::lemma_small_mod((x[15] + 1) as nat, m64() as nat);
    lemma_s_b(is, c16, mem, lp);
    let c17 = exec_b(is, c16, mem, 1)->0;
    lemma_then(is, ck, c14, c15, mem, 8, 1);
    lemma_then(is, ck, c15, c16, mem, 9, 1);
    lemma_then(is, ck, c16, c17, mem, 10, 1);
    (11, c17)
}

/// The bail check's second half at `a + 6` (the subject's unit at or
/// above 0x80; `a` the check's start but for the Turkish words): the
/// group's unit again, to the bail exit at `K`, `k`, `S`, `s`, else on to
/// the compare.
proof fn lemma_turn_kkss(is: Seq<Insn>, c: Bm, mem: BMem, a: int, lp: int) -> (r: (nat, Bm))
    requires
        at_code(is, a + 3, bail_tl(a)),
        a == lp + 6,
        place(lp),
        place(a + 15),
        c.m.pc == a + 6,
        regs_ok(c.m),
        0 <= c.m.x[15] < mem.subj.len(),
    ensures
        r.0 >= 1,
        exec_b(is, c, mem, r.0) == Some(r.1),
        r.1.blk == c.blk && r.1.fr == c.fr,
        regs_ok(r.1.m),
        forall|q: int| 0 <= q < 32 && q != 9 ==> #[trigger] r.1.m.x[q] == c.m.x[q],
        r.1.m.pc == if kkss(mem.subj[c.m.x[15]] as int) {
            b3_pc()
        } else {
            a + 15
        },
{
    let tl = bail_tl(a);
    let ub = mem.subj[c.m.x[15]];
    lemma_at(is, a + 3, tl, 3);
    lemma_at(is, a + 3, tl, 4);
    lemma_at(is, a + 3, tl, 5);
    lemma_at(is, a + 3, tl, 6);
    lemma_at(is, a + 3, tl, 7);
    lemma_at(is, a + 3, tl, 8);
    lemma_at(is, a + 3, tl, 9);
    lemma_at(is, a + 3, tl, 10);
    lemma_at(is, a + 3, tl, 11);
    lemma_s_ldrb(is, c, mem, 9, 15);
    let e0 = exec_b(is, c, mem, 1)->0;
    lemma_s_cmp9(is, e0, mem, 0x4b);
    let e1 = exec_b(is, e0, mem, 1)->0;
    lemma_s_bc(is, e1, mem, Cond::Eq, b3_pc());
    let e2 = exec_b(is, e1, mem, 1)->0;
    lemma_then(is, c, e0, e1, mem, 1, 1);
    lemma_then(is, c, e1, e2, mem, 2, 1);
    if ub == 0x4b {
        return (3, e2);
    }
    lemma_s_cmp9(is, e2, mem, 0x6b);
    let e3 = exec_b(is, e2, mem, 1)->0;
    lemma_s_bc(is, e3, mem, Cond::Eq, b3_pc());
    let e4 = exec_b(is, e3, mem, 1)->0;
    lemma_then(is, c, e2, e3, mem, 3, 1);
    lemma_then(is, c, e3, e4, mem, 4, 1);
    if ub == 0x6b {
        return (5, e4);
    }
    lemma_s_cmp9(is, e4, mem, 0x53);
    let e5 = exec_b(is, e4, mem, 1)->0;
    lemma_s_bc(is, e5, mem, Cond::Eq, b3_pc());
    let e6 = exec_b(is, e5, mem, 1)->0;
    lemma_then(is, c, e4, e5, mem, 5, 1);
    lemma_then(is, c, e5, e6, mem, 6, 1);
    if ub == 0x53 {
        return (7, e6);
    }
    lemma_s_cmp9(is, e6, mem, 0x73);
    let e7 = exec_b(is, e6, mem, 1)->0;
    lemma_s_bc(is, e7, mem, Cond::Eq, b3_pc());
    let e8 = exec_b(is, e7, mem, 1)->0;
    lemma_then(is, c, e6, e7, mem, 7, 1);
    lemma_then(is, c, e7, e8, mem, 8, 1);
    (9, e8)
}

/// One turn of the wide loop from its head: back at the head with the
/// cursor further on and the rest of the compare the same
/// ([`refw_walk`]), or at the template's end, the backtrack routine or
/// the bail exit as the compare answers there.
#[verifier::spinoff_prover]
proof fn lemma_refw_turn(
    is: Seq<Insn>,
    c: Bm,
    mem: BMem,
    lp: int,
    l: BtLay,
    tk: bool,
    ks: Seq<u32>,
    kes: Seq<Seq<u8>>,
    cls: Seq<Seq<Seq<u8>>>,
) -> (r: (nat, Bm))
    requires
        refw_pre(is, c, mem, lp, l, tk, ks, kes, cls),
        c.m.pc == lp,
    ensures
        r.0 >= 1,
        exec_b(is, c, mem, r.0) == Some(r.1),
        kept_ref(r.1, c),
        r.1.m.x[14] == c.m.x[14],
        r.1.m.pc == lp ==> refw_pre(is, r.1, mem, lp, l, tk, ks, kes, cls) && r.1.m.x[15] > c.m.x[15] && refw_walk(
            mem.fold,
            tk,
            ks,
            mem.subj,
            mem.subj,
            c.m.x[2],
            c.m.x[15],
            c.m.x[14],
        ) == refw_walk(mem.fold, tk, ks, mem.subj, mem.subj, r.1.m.x[2], r.1.m.x[15], c.m.x[14]),
        r.1.m.pc != lp ==> refw_out(
            refw_walk(mem.fold, tk, ks, mem.subj, mem.subj, c.m.x[2], c.m.x[15], c.m.x[14]),
            r.1.m.pc,
            r.1.m.x[2],
            refw_end(lp, tk, kes, cls),
            l.back,
        ),
{
    let x = c.m.x;
    let s = mem.subj;
    let e = x[14];
    let kp = refw_kp(lp, tk);
    lemma_keys_len(kes, cls, 0);
    lemma_walk_cases(mem.fold, tk, ks, s, x[2], x[15], e);
    let (k1, c1) = lemma_turn_head(is, c, mem, lp, l, tk, kes, cls);
    if x[15] >= e || x[2] >= x[1] {
        return (k1, c1);
    }
    if s[x[15]] >= 0x80 || tk_unit(tk, s[x[15]]) {
        // The wide block, past the bail check's first three words, and
        // under Turkish casing `I`'s or `i`'s compare (BT-ref-tk).
        lemma_loop_split(is, lp, l, tk, kes, cls);
        let a = lp + 6;
        lemma_bail_split(is, a, kp, tk);
        let bh = bail_hd(a, kp);
        let bt = bail_tk(a, kp, tk);
        lemma_at(is, a, bh, 0);
        lemma_at(is, a, bh, 1);
        lemma_at(is, a, bh, 2);
        lemma_s_ldrb(is, c1, mem, 9, 15);
        let d1 = exec_b(is, c1, mem, 1)->0;
        lemma_s_cmp9(is, d1, mem, 0x80);
        let d2 = exec_b(is, d1, mem, 1)->0;
        lemma_s_bc(is, d2, mem, Cond::Hs, kp);
        let d3 = exec_b(is, d2, mem, 1)->0;
        lemma_then(is, c, c1, d1, mem, k1, 1);
        lemma_then(is, c, d1, d2, mem, k1 + 1, 1);
        lemma_then(is, c, d2, d3, mem, k1 + 2, 1);
        let mut k3: nat = (k1 + 3) as nat;
        let mut e3 = d3;
        if s[x[15]] < 0x80 {
            lemma_at(is, a + 3, bt, 0);
            lemma_at(is, a + 3, bt, 1);
            lemma_s_cmp9(is, d3, mem, 0x49);
            let t1 = exec_b(is, d3, mem, 1)->0;
            lemma_s_bc(is, t1, mem, Cond::Eq, kp);
            let t2 = exec_b(is, t1, mem, 1)->0;
            lemma_then(is, c, d3, t1, mem, k1 + 3, 1);
            lemma_then(is, c, t1, t2, mem, k1 + 4, 1);
            k3 = (k1 + 5) as nat;
            e3 = t2;
            if s[x[15]] != 0x49 {
                lemma_at(is, a + 3, bt, 2);
                lemma_at(is, a + 3, bt, 3);
                lemma_s_cmp9(is, t2, mem, 0x69);
                let t3 = exec_b(is, t2, mem, 1)->0;
                lemma_s_bc(is, t3, mem, Cond::Eq, kp);
                let t4 = exec_b(is, t3, mem, 1)->0;
                lemma_then(is, c, t2, t3, mem, k1 + 5, 1);
                lemma_then(is, c, t3, t4, mem, k1 + 6, 1);
                k3 = (k1 + 7) as nat;
                e3 = t4;
            }
        }
        assert(exec_b(is, c, mem, k3) == Some(e3));
        assert(e3.m.pc == kp && e3.m.x[15] == x[15] && e3.m.x[14] == e && e3.m.x[2] == x[2] && e3.m.x[1] == x[1]);
        assert(regs_ok(e3.m) && e3.blk == c.blk && e3.fr == c.fr);
        let (k, d) = lemma_keys_run(is, e3, mem, kp, tk, ks, kes, cls, 0, l.back, lp, b3_pc(), x[15]);
        lemma_then(is, c, e3, d, mem, k3, k);
        lemma_key_at(ks, s, x[15], e, 0);
        if let Some(i) = key_at(ks, s, x[15], e, 0) {
            lemma_ckey(ks[i], tk);
            if let Some(p2) = mem_at(kclass(ks[i], tk), s, x[2], 0) {
                let j = lemma_mem_found(kclass(ks[i], tk), s, x[2], 0);
                reveal(literal_spec);
            }
        }
        return ((k3 + k) as nat, d);
    }
    let (k2, d) = lemma_turn_ascii(is, c1, mem, lp, l, tk, kes, cls);
    lemma_then(is, c, c1, d, mem, k1, k2);
    assert(crate::tables::LCC_OFFSET == 0);
    ((k1 + k2) as nat, d)
}

/// The wide loop from its head ([`refw_loop_insns`]): to the template's
/// end with the position where the compare ends ([`refw_walk`]), to the
/// backtrack routine where it fails, and to the bail exit where it bails.
pub(crate) proof fn lemma_refw_loop(
    is: Seq<Insn>,
    c: Bm,
    mem: BMem,
    lp: int,
    l: BtLay,
    tk: bool,
    ks: Seq<u32>,
    kes: Seq<Seq<u8>>,
    cls: Seq<Seq<Seq<u8>>>,
) -> (r: (nat, Bm))
    requires
        refw_pre(is, c, mem, lp, l, tk, ks, kes, cls),
        c.m.pc == lp,
    ensures
        r.0 >= 1,
        exec_b(is, c, mem, r.0) == Some(r.1),
        kept_ref(r.1, c),
        refw_out(
            refw_walk(mem.fold, tk, ks, mem.subj, mem.subj, c.m.x[2], c.m.x[15], c.m.x[14]),
            r.1.m.pc,
            r.1.m.x[2],
            refw_end(lp, tk, kes, cls),
            l.back,
        ),
    decreases c.m.x[14] - c.m.x[15],
{
    let (j, d) = lemma_refw_turn(is, c, mem, lp, l, tk, ks, kes, cls);
    if d.m.pc != lp {
        return (j, d);
    }
    let (j2, d2) = lemma_refw_loop(is, d, mem, lp, l, tk, ks, kes, cls);
    lemma_then(is, c, d, d2, mem, j, j2);
    assert forall|q: int| 0 <= q < 32 && q != 2 && q != 9 && q != 10 && q != 11 && q != 14 && q != 15 implies #[trigger] d2.m.x[q]
        == c.m.x[q] by {
        assert(d2.m.x[q] == d.m.x[q]);
    }
    (j + j2, d2)
}


// ---- JS1 and JS2: the facts ----

/// The facts at the trie's node at depth `j`: the loop's head's from the
/// keys at depth 0, else the position moved on ([`ut_out`]).
pub(crate) open spec fn tsf(j: int) -> Facts {
    if j == 0 {
        hd()
    } else {
        ut_out(hd())
    }
}

/// The facts of the trie at depth `j` over `cs` ([`tri_insns`]).
pub(crate) open spec fn tri_f(cs: Seq<Seq<u8>>, j: int) -> Seq<Facts>
    decreases 5 - j, 1int, 0int,
{
    if cs.len() == 0 || j < 0 || j > 4 || cs[0].len() <= j {
        seq![tsf(j)]
    } else {
        seq![tsf(j), fcf(tsf(j)), Facts { lt: true, ..tsf(j) }, Facts { lt: true, ..tsf(j) }] + same(
            (2 * cs.len() + 1) as int,
            ut_out(hd()),
        ) + kids_f(cs, j, 0)
    }
}

/// The facts of the children `i..` of the trie's node at depth `j`.
pub(crate) open spec fn kids_f(cs: Seq<Seq<u8>>, j: int, i: int) -> Seq<Facts>
    decreases 5 - j, 0int, cs.len() - i,
{
    if i < 0 || i >= cs.len() || j < 0 || j > 4 {
        seq![]
    } else {
        tri_f(pick(cs, j, cs[i][j]), j + 1) + kids_f(cs, j, i + 1)
    }
}

/// [`tri_f`]'s and [`kids_f`]'s lengths and first facts.
proof fn lemma_tri_f_len(cs: Seq<Seq<u8>>, j: int)
    ensures
        tri_f(cs, j).len() == tri_len(cs, j),
        tri_f(cs, j)[0] == tsf(j),
    decreases 5 - j, 1int, 0int,
{
    if !(cs.len() == 0 || j < 0 || j > 4 || cs[0].len() <= j) {
        lemma_kids_f_len(cs, j, 0);
    }
}

/// [`kids_f`]'s length.
proof fn lemma_kids_f_len(cs: Seq<Seq<u8>>, j: int, i: int)
    ensures
        kids_f(cs, j, i).len() == kids_len(cs, j, i),
    decreases 5 - j, 0int, cs.len() - i,
{
    if !(i < 0 || i >= cs.len() || j < 0 || j > 4) {
        lemma_tri_f_len(pick(cs, j, cs[i][j]), j + 1);
        lemma_kids_f_len(cs, j, i + 1);
    }
}

/// The child `m`'s facts are at its address.
proof fn lemma_kid_f_at(fs: Seq<Facts>, k: int, cs: Seq<Seq<u8>>, j: int, i: int, m: int)
    requires
        at_f(fs, kaddr(k, cs, j, i), kids_f(cs, j, i)),
        0 <= i <= m < cs.len(),
        0 <= j <= 4,
    ensures
        at_f(fs, kaddr(k, cs, j, m), tri_f(pick(cs, j, cs[m][j]), j + 1)),
    decreases m - i,
{
    let a = kaddr(k, cs, j, i);
    let c = pick(cs, j, cs[i][j]);
    lemma_tri_f_len(c, j + 1);
    lemma_at_f_split(fs, a, tri_f(c, j + 1), kids_f(cs, j, i + 1));
    if m > i {
        assert(kaddr(k, cs, j, i + 1) == a + tri_len(c, j + 1));
        lemma_kid_f_at(fs, k, cs, j, i + 1, m);
    }
}

/// The trie at `a` over `cs` at depth `j` is certified: every word in
/// the profile, in bounds under its facts, its branches forward but the
/// matched candidate's to the loop's head `lp`, past the position's move.
#[verifier::spinoff_prover]
proof fn lemma_tri_cert(is: Seq<Insn>, fs: Seq<Facts>, sh: Shape, l: BtLay, a: int, cs: Seq<Seq<u8>>, j: int, lp: int)
    requires
        lctx(is, fs, sh, l),
        0 <= j,
        j == 0 ==> forall|m: int| 0 <= m < cs.len() ==> 1 <= (#[trigger] cs[m]).len(),
        forall|m: int| 0 <= m < cs.len() ==> (#[trigger] cs[m]).len() <= 4,
        0 <= lp < a,
        at_code(is, a, tri_insns(a, cs, j, l.back, lp)),
        at_f(fs, a, tri_f(cs, j)),
        a + tri_len(cs, j) <= l.back,
        fs[lp] == hd(),
        !exit_bt(is, lp),
    ensures
        forall|pc: int| a <= pc < a + tri_len(cs, j) ==> #[trigger] lok(is, fs, sh, pc),
    decreases 5 - j, 1int,
{
    lemma_tri_len(a, cs, j, l.back, lp);
    lemma_tri_f_len(cs, j);
    let t = tri_insns(a, cs, j, l.back, lp);
    if cs.len() == 0 || j > 4 || cs[0].len() <= j {
        lemma_at(is, a, t, 0);
        assert(fs[a + 0] == tri_f(cs, j)[0]);
        lemma_br(a, l.back);
        lemma_br(a, lp);
        if cs.len() > 0 && j <= 4 {
            assert(j > 0);
        }
        assert(lok(is, fs, sh, a));
        assert forall|pc: int| a <= pc < a + tri_len(cs, j) implies #[trigger] lok(is, fs, sh, pc) by {
            assert(pc == a);
        }
        return;
    }
    let s = tsf(j);
    let u = ut_out(hd());
    let d = a + 4;
    let n = cs.len() as int;
    let k = d + 2 * n + 1;
    let h = seq![Insn::CmpX2X1, bc(a + 1, Cond::Hs, l.back), Insn::LdrbSubject { t: 9, m: 2 }, Insn::AddX2];
    let ds = dsp_insns(d, cs, j, 0, k);
    let tl = seq![b_to(d + 2 * n, l.back)];
    let ks = kids_insns(k, cs, j, 0, l.back, lp);
    let hf = seq![s, fcf(s), Facts { lt: true, ..s }, Facts { lt: true, ..s }];
    let mf = same(2 * n + 1, u);
    let kf = kids_f(cs, j, 0);
    assert(t == h + ds + tl + ks);
    assert(tri_f(cs, j) == hf + mf + kf);
    lemma_dsp_len(d, cs, j, 0, k);
    lemma_kids_len(k, cs, j, 0, l.back, lp);
    lemma_kids_f_len(cs, j, 0);
    lemma_at_code_split(is, a, h + ds + tl, ks);
    lemma_at_code_split(is, a, h + ds, tl);
    lemma_at_code_split(is, a, h, ds);
    lemma_at_f_split(fs, a, hf + mf, kf);
    lemma_at_f_split(fs, a, hf, mf);
    lemma_same(fs, a + 4, 2 * n + 1, u);
    assert(k + kids_len(cs, j, 0) == a + tri_len(cs, j));
    assert(fs[a + 0] == hf[0] && fs[a + 1] == hf[1] && fs[a + 2] == hf[2] && fs[a + 3] == hf[3]);
    assert(fs[a + 4] == u);
    assert(j < 4);
    lemma_tri_head_cert(is, fs, sh, l, a, j);
    lemma_tri_dsp_all(is, fs, sh, l, d, cs, j, k, lp);
    lemma_tri_kids_cert(is, fs, sh, l, k, cs, j, lp);
    assert forall|pc: int| a <= pc < a + tri_len(cs, j) implies #[trigger] lok(is, fs, sh, pc) by {
        if pc < a + 4 {
        } else if pc <= d + 2 * n {
        } else {
        }
    }
}

/// The trie node's head at `a` (`cmp x2, x1; b.hs back; ldrb w9, [x0,
/// x2]; add x2, x2, #1`) is certified.
#[verifier::spinoff_prover]
proof fn lemma_tri_head_cert(is: Seq<Insn>, fs: Seq<Facts>, sh: Shape, l: BtLay, a: int, j: int)
    requires
        lctx(is, fs, sh, l),
        0 <= a,
        a + 4 < l.back,
        at_code(is, a, seq![Insn::CmpX2X1, bc(a + 1, Cond::Hs, l.back), Insn::LdrbSubject { t: 9, m: 2 }, Insn::AddX2]),
        fs[a] == tsf(j),
        fs[a + 1] == fcf(tsf(j)),
        fs[a + 2] == (Facts { lt: true, ..tsf(j) }),
        fs[a + 3] == (Facts { lt: true, ..tsf(j) }),
        fs[a + 4] == ut_out(hd()),
    ensures
        forall|pc: int| a <= pc < a + 4 ==> #[trigger] lok(is, fs, sh, pc),
{
    let h = seq![Insn::CmpX2X1, bc(a + 1, Cond::Hs, l.back), Insn::LdrbSubject { t: 9, m: 2 }, Insn::AddX2];
    lemma_at(is, a, h, 0);
    lemma_at(is, a, h, 1);
    lemma_at(is, a, h, 2);
    lemma_at(is, a, h, 3);
    lemma_br(a + 1, l.back);
    assert(lok(is, fs, sh, a));
    assert(lok(is, fs, sh, a + 1));
    assert(lok(is, fs, sh, a + 2));
    assert(lok(is, fs, sh, a + 3));
    assert forall|pc: int| a <= pc < a + 4 implies #[trigger] lok(is, fs, sh, pc) by {
        assert(pc == a || pc == a + 1 || pc == a + 2 || pc == a + 3);
    }
}

/// The trie node's dispatch at `d` and its last `b back` are certified.
#[verifier::spinoff_prover]
proof fn lemma_tri_dsp_all(is: Seq<Insn>, fs: Seq<Facts>, sh: Shape, l: BtLay, d: int, cs: Seq<Seq<u8>>, j: int, k: int, lp: int)
    requires
        lctx(is, fs, sh, l),
        0 <= j < 4,
        0 <= d,
        cs.len() > 0,
        k == d + 2 * cs.len() + 1,
        at_code(is, d, dsp_insns(d, cs, j, 0, k)),
        at_code(is, d + 2 * cs.len(), seq![b_to(d + 2 * cs.len(), l.back)]),
        at_f(fs, k, kids_f(cs, j, 0)),
        k + kids_len(cs, j, 0) <= l.back,
        forall|y: int| d <= y <= d + 2 * cs.len() ==> fs[y] == ut_out(hd()),
    ensures
        forall|x: int| d <= x <= d + 2 * cs.len() ==> #[trigger] lok(is, fs, sh, x),
{
    let n = cs.len() as int;
    assert forall|m: int| 0 <= m < n implies k <= #[trigger] kaddr(k, cs, j, m) && kaddr(k, cs, j, m) < k + kids_len(
        cs,
        j,
        0,
    ) && fs[kaddr(k, cs, j, m)] == tsf(j + 1) by {
        lemma_kids_mono(cs, j, 0, m);
        lemma_kids_mono(cs, j, m, m + 1);
        lemma_tri_len(0, pick(cs, j, cs[m][j]), j + 1, 0, 0);
        assert(kids_len(cs, j, m) == tri_len(pick(cs, j, cs[m][j]), j + 1) + kids_len(cs, j, m + 1));
        lemma_kid_f_at(fs, k, cs, j, 0, m);
        lemma_tri_f_len(pick(cs, j, cs[m][j]), j + 1);
        assert(fs[kaddr(k, cs, j, m) + 0] == tri_f(pick(cs, j, cs[m][j]), j + 1)[0]);
    }
    assert forall|x: int| d <= x <= d + 2 * n implies #[trigger] lok(is, fs, sh, x) by {
        if x < d + 2 * n {
            lemma_dsp_cert(is, fs, sh, l, d, cs, j, 0, k, x);
        } else {
            lemma_at(is, x, seq![b_to(x, l.back)], 0);
            lemma_br(x, l.back);
        }
    }
}

/// The trie node's children from `k` are certified.
#[verifier::spinoff_prover]
proof fn lemma_tri_kids_cert(is: Seq<Insn>, fs: Seq<Facts>, sh: Shape, l: BtLay, k: int, cs: Seq<Seq<u8>>, j: int, lp: int)
    requires
        lctx(is, fs, sh, l),
        0 <= j < 4,
        forall|m: int| 0 <= m < cs.len() ==> (#[trigger] cs[m]).len() <= 4,
        0 <= lp < k,
        at_code(is, k, kids_insns(k, cs, j, 0, l.back, lp)),
        at_f(fs, k, kids_f(cs, j, 0)),
        k + kids_len(cs, j, 0) <= l.back,
        fs[lp] == hd(),
        !exit_bt(is, lp),
    ensures
        forall|x: int| k <= x < k + kids_len(cs, j, 0) ==> #[trigger] lok(is, fs, sh, x),
    decreases 5 - j, 0int,
{
    assert forall|x: int| k <= x < k + kids_len(cs, j, 0) implies #[trigger] lok(is, fs, sh, x) by {
        if cs.len() == 0 {
            assert(kids_len(cs, j, 0) == 0);
        }
        let m = lemma_kid_of(k, cs, j, 0, x);
        lemma_kid_at(is, k, cs, j, 0, m, l.back, lp);
        lemma_kid_f_at(fs, k, cs, j, 0, m);
        let f = pick(cs, j, cs[m][j]);
        lemma_pick(cs, j, cs[m][j]);
        assert forall|q: int| 0 <= q < f.len() implies (#[trigger] f[q]).len() <= 4 by {
            assert(cs.contains(f[q]));
        }
        lemma_kids_mono(cs, j, 0, m);
        lemma_kids_mono(cs, j, m, m + 1);
        assert(kids_len(cs, j, m) == tri_len(f, j + 1) + kids_len(cs, j, m + 1));
        lemma_tri_cert(is, fs, sh, l, kaddr(k, cs, j, m), f, j + 1, lp);
    }
}

/// The child the word `x` past the children's start `k` is in.
proof fn lemma_kid_of(k: int, cs: Seq<Seq<u8>>, j: int, i: int, x: int) -> (m: int)
    requires
        0 <= i < cs.len(),
        0 <= j <= 4,
        kaddr(k, cs, j, i) <= x < k + kids_len(cs, j, 0),
    ensures
        i <= m < cs.len(),
        kaddr(k, cs, j, m) <= x < kaddr(k, cs, j, m) + tri_len(pick(cs, j, cs[m][j]), j + 1),
    decreases cs.len() - i,
{
    lemma_kids_len(0, cs, j, i + 1, 0, 0);
    assert(kids_len(cs, j, i) == tri_len(pick(cs, j, cs[i][j]), j + 1) + kids_len(cs, j, i + 1));
    if x < kaddr(k, cs, j, i) + tri_len(pick(cs, j, cs[i][j]), j + 1) {
        i
    } else {
        if i + 1 >= cs.len() {
            assert(kids_len(cs, j, i + 1) == 0);
        }
        lemma_kid_of(k, cs, j, i + 1, x)
    }
}

/// A word `x` of the dispatch from candidate `i` at `d` is certified.
proof fn lemma_dsp_cert(is: Seq<Insn>, fs: Seq<Facts>, sh: Shape, l: BtLay, d: int, cs: Seq<Seq<u8>>, j: int, i: int, k: int, x: int)
    requires
        lctx(is, fs, sh, l),
        0 <= i <= cs.len(),
        0 <= j < 4,
        d <= x,
        at_code(is, d, dsp_insns(d, cs, j, i, k)),
        d + 2 * (cs.len() - i) <= l.back,
        forall|y: int| d <= y <= d + 2 * (cs.len() - i) ==> fs[y] == ut_out(hd()),
        forall|m: int| i <= m < cs.len() ==> d + 2 * (cs.len() - i) < #[trigger] kaddr(k, cs, j, m) < l.back,
        forall|m: int| i <= m < cs.len() ==> fs[kaddr(k, cs, j, m)] == tsf(j + 1),
    ensures
        x < d + 2 * (cs.len() - i) ==> lok(is, fs, sh, x),
    decreases cs.len() - i,
{
    if i >= cs.len() || x >= d + 2 * (cs.len() - i) {
        return;
    }
    let h = seq![Insn::CmpImm { n: 9, imm: cs[i][j] as u32 }, bc(d + 1, Cond::Eq, kaddr(k, cs, j, i))];
    assert(dsp_insns(d, cs, j, i, k) == h + dsp_insns(d + 2, cs, j, i + 1, k));
    lemma_at_code_split(is, d, h, dsp_insns(d + 2, cs, j, i + 1, k));
    if x >= d + 2 {
        lemma_dsp_cert(is, fs, sh, l, d + 2, cs, j, i + 1, k, x);
        return;
    }
    lemma_at(is, d, h, 0);
    lemma_at(is, d, h, 1);
    lemma_br(d + 1, kaddr(k, cs, j, i));
    assert(cs[i][j] < 256);
    if x == d {
        assert(lok(is, fs, sh, d));
    } else {
        assert(lok(is, fs, sh, d + 1));
    }
}

/// The facts of a key's compares from unit `j` ([`kchk_insns`]): the
/// loop's head's, but `f151` past `cmp x15, x1`, `l15` past its `b.hs`
/// and `b9` past the load.
pub(crate) open spec fn kchk_f(n: int, j: int) -> Seq<Facts>
    decreases n - j,
{
    if j < 0 || j >= n {
        seq![]
    } else {
        (if j == 0 {
            seq![]
        } else {
            seq![hd()]
        }) + seq![
            hd(),
            hd(),
            hd(),
            Facts { f151: true, ..hd() },
            Facts { l15: true, ..hd() },
            Facts { b9: true, ..hd() },
            hd(),
        ] + kchk_f(n, j + 1)
    }
}

/// The facts of a key ([`key_insns`]): its compares', the loop head's
/// at the cursor's move, the trie's and at the pads.
pub(crate) open spec fn key_f(kb: Seq<u8>, cs: Seq<Seq<u8>>) -> Seq<Facts> {
    kchk_f(kb.len() as int, 0) + seq![hd()] + tri_f(cs, 0) + same((2 * kb.len() - 1) as int, hd())
}

/// The facts of the keys `i..` ([`keys_insns`]).
pub(crate) open spec fn keys_f(kes: Seq<Seq<u8>>, cls: Seq<Seq<Seq<u8>>>, i: int) -> Seq<Facts>
    decreases kes.len() - i,
{
    if i < 0 || i >= kes.len() || i >= cls.len() {
        seq![hd()]
    } else {
        key_f(kes[i], cls[i]) + keys_f(kes, cls, i + 1)
    }
}

/// [`kchk_f`]'s length and first facts.
proof fn lemma_kchk_f_len(n: int, j: int)
    requires
        0 <= j <= n,
    ensures
        kchk_f(n, j).len() == if j == 0 && n > 0 {
            8 * n - 1
        } else {
            8 * (n - j)
        },
        j < n ==> kchk_f(n, j)[0] == hd(),
    decreases n - j,
{
    if j < n {
        lemma_kchk_f_len(n, j + 1);
    }
}

/// [`keys_f`]'s length and first facts.
proof fn lemma_keys_f_len(kes: Seq<Seq<u8>>, cls: Seq<Seq<Seq<u8>>>, i: int)
    requires
        forall|m: int| 0 <= m < kes.len() ==> 1 <= (#[trigger] kes[m]).len(),
    ensures
        keys_f(kes, cls, i).len() == keys_len(kes, cls, i),
        keys_f(kes, cls, i)[0] == hd(),
    decreases kes.len() - i,
{
    if !(i < 0 || i >= kes.len() || i >= cls.len()) {
        let n = kes[i].len() as int;
        lemma_kchk_f_len(n, 0);
        lemma_tri_f_len(cls[i], 0);
        lemma_keys_f_len(kes, cls, i + 1);
        assert(key_f(kes[i], cls[i])[0] == hd());
    }
}

/// A key's compares from unit `j` are certified.
#[verifier::spinoff_prover]
proof fn lemma_kchk_cert(is: Seq<Insn>, fs: Seq<Facts>, sh: Shape, l: BtLay, a: int, kb: Seq<u8>, j: int, p0: int)
    requires
        lctx(is, fs, sh, l),
        0 <= j < kb.len() <= 4,
        0 <= a,
        at_code(is, a, kchk_insns(a, kb, j, p0)),
        at_f(fs, a, kchk_f(kb.len() as int, j)),
        a + 8 * (kb.len() - j) <= p0,
        p0 + 2 * kb.len() <= l.back,
        forall|m: int| 0 <= m < kb.len() ==> fs[#[trigger] kpad(p0, m)] == hd(),
        sub(fs[a + kchk_insns(a, kb, j, p0).len()], hd()),
    ensures
        forall|x: int| a <= x < a + kchk_insns(a, kb, j, p0).len() ==> #[trigger] lok(is, fs, sh, x),
    decreases kb.len() - j,
{
    let n = kb.len() as int;
    let pd = kpad(p0, j);
    let h: Seq<Insn> = if j == 0 {
        seq![]
    } else {
        seq![Insn::AddImm { d: 15, n: 15, imm: 1 }]
    };
    let hf: Seq<Facts> = if j == 0 {
        seq![]
    } else {
        seq![hd()]
    };
    let b = a + h.len();
    let body = kchk_unit(b, kb[j], pd);
    let bf = kchk_unit_f();
    let rest = kchk_insns(b + 7, kb, j + 1, p0);
    assert(kchk_insns(a, kb, j, p0) == h + body + rest);
    assert(kchk_f(n, j) == hf + bf + kchk_f(n, j + 1));
    lemma_kchk_len(b + 7, kb, j + 1, p0);
    lemma_kchk_f_len(n, j + 1);
    lemma_at_code_split(is, a, h + body, rest);
    lemma_at_code_split(is, a, h, body);
    lemma_at_f_split(fs, a, hf + bf, kchk_f(n, j + 1));
    lemma_at_f_split(fs, a, hf, bf);
    if j + 1 < n {
        lemma_kchk_cert(is, fs, sh, l, b + 7, kb, j + 1, p0);
        assert(fs[b + 7 + 0] == hd());
    }
    assert(fs[b + 7] == hd() || sub(fs[b + 7], hd()));
    assert(fs[pd] == hd());
    // The unit's compares on a prover of their own (rlimit headroom,
    // #2321).
    lemma_kchk_unit_cert(is, fs, sh, l, b, kb[j], pd);
    if j > 0 {
        lemma_at(is, a, h, 0);
        assert(fs[a + 0] == hd());
        assert(fs[a + 1] == hd());
        assert(lok(is, fs, sh, a));
    }
    assert forall|x: int| a <= x < a + kchk_insns(a, kb, j, p0).len() implies #[trigger] lok(is, fs, sh, x) by {
        if x < b + 7 {
            assert(x == a || b <= x < b + 7);
        }
    }
}

/// One unit's compares of [`kchk_insns`] at `b`, unit `c`, a miss to the
/// pad `pd`.
pub(crate) open spec fn kchk_unit(b: int, c: u8, pd: int) -> Seq<Insn> {
    seq![
        Insn::CmpReg { n: 15, m: 14 },
        bc(b + 1, Cond::Hs, pd),
        Insn::CmpReg { n: 15, m: 1 },
        bc(b + 3, Cond::Hs, pd),
        Insn::LdrbSubject { t: 9, m: 15 },
        Insn::CmpImm { n: 9, imm: c as u32 },
        bc(b + 6, Cond::Ne, pd),
    ]
}

/// The facts of [`kchk_unit`] ([`kchk_f`]'s seven).
pub(crate) open spec fn kchk_unit_f() -> Seq<Facts> {
    seq![
        hd(),
        hd(),
        hd(),
        Facts { f151: true, ..hd() },
        Facts { l15: true, ..hd() },
        Facts { b9: true, ..hd() },
        hd(),
    ]
}

/// One unit's compares at `b` ([`kchk_unit`]) are certified, given
/// [`hd`] at the pad and at or under it past them.
#[verifier::spinoff_prover]
proof fn lemma_kchk_unit_cert(is: Seq<Insn>, fs: Seq<Facts>, sh: Shape, l: BtLay, b: int, c: u8, pd: int)
    requires
        lctx(is, fs, sh, l),
        0 <= b,
        b + 7 <= pd < l.back,
        at_code(is, b, kchk_unit(b, c, pd)),
        at_f(fs, b, kchk_unit_f()),
        fs[pd] == hd(),
        fs[b + 7] == hd() || sub(fs[b + 7], hd()),
    ensures
        forall|x: int| b <= x < b + 7 ==> #[trigger] lok(is, fs, sh, x),
{
    let body = kchk_unit(b, c, pd);
    let bf = kchk_unit_f();
    lemma_br(b + 1, pd);
    lemma_br(b + 3, pd);
    lemma_br(b + 6, pd);
    lemma_at(is, b, body, 0);
    lemma_at(is, b, body, 1);
    lemma_at(is, b, body, 2);
    lemma_at(is, b, body, 3);
    lemma_at(is, b, body, 4);
    lemma_at(is, b, body, 5);
    lemma_at(is, b, body, 6);
    assert(fs[b + 0] == bf[0] && fs[b + 1] == bf[1] && fs[b + 2] == bf[2] && fs[b + 3] == bf[3] && fs[b + 4] == bf[4]
        && fs[b + 5] == bf[5] && fs[b + 6] == bf[6]);
    assert(lok(is, fs, sh, b));
    assert(lok(is, fs, sh, b + 1));
    assert(lok(is, fs, sh, b + 2));
    assert(lok(is, fs, sh, b + 3));
    assert(lok(is, fs, sh, b + 4));
    assert(lok(is, fs, sh, b + 5));
    assert(lok(is, fs, sh, b + 6));
    assert forall|x: int| b <= x < b + 7 implies #[trigger] lok(is, fs, sh, x) by {
        assert(x == b || x == b + 1 || x == b + 2 || x == b + 3 || x == b + 4 || x == b + 5 || x == b + 6);
    }
}

/// A key's pads from unit `j` are certified. In a prover of its own: in
/// the module's shared one its query is unstable (1.3M on main 175ff8bb,
/// past the cap beside BT-look-cond-u S1's unrelated definitions).
#[verifier::spinoff_prover]
proof fn lemma_pads_cert(is: Seq<Insn>, fs: Seq<Facts>, sh: Shape, l: BtLay, p0: int, n: int, j: int, next: int)
    requires
        lctx(is, fs, sh, l),
        0 <= j <= n <= 4,
        0 <= p0,
        at_code(is, kpad(p0, j), pads_insns(p0, n, j, next)),
        forall|x: int| p0 <= x < p0 + 2 * n - 1 ==> fs[x] == hd(),
        p0 + 2 * n - 1 <= next < l.back,
        sub(fs[next], hd()),
    ensures
        forall|x: int| kpad(p0, j) <= x < p0 + 2 * n - 1 ==> #[trigger] lok(is, fs, sh, x),
    decreases n - j,
{
    if j >= n {
        return;
    }
    if j == 0 {
        let h = seq![b_to(p0, next)];
        assert(pads_insns(p0, n, 0, next) == h + pads_insns(p0, n, 1, next));
        lemma_at_code_split(is, p0, h, pads_insns(p0, n, 1, next));
        lemma_at(is, p0, h, 0);
        lemma_br(p0, next);
        assert(lok(is, fs, sh, p0));
        lemma_pads_cert(is, fs, sh, l, p0, n, 1, next);
    } else {
        let q = kpad(p0, j);
        let h = seq![Insn::SubImm { d: 15, n: 15, imm: j as u32 }, b_to(q + 1, next)];
        assert(pads_insns(p0, n, j, next) == h + pads_insns(p0, n, j + 1, next));
        lemma_at_code_split(is, q, h, pads_insns(p0, n, j + 1, next));
        lemma_at(is, q, h, 0);
        lemma_at(is, q, h, 1);
        lemma_br(q + 1, next);
        assert(fs[q] == hd() && fs[q + 1] == hd());
        assert(lok(is, fs, sh, q));
        assert(lok(is, fs, sh, q + 1));
        lemma_pads_cert(is, fs, sh, l, p0, n, j + 1, next);
    }
}

/// A key at `a` ([`key_insns`]) is certified.
proof fn lemma_key_cert(
    is: Seq<Insn>,
    fs: Seq<Facts>,
    sh: Shape,
    l: BtLay,
    a: int,
    kb: Seq<u8>,
    cs: Seq<Seq<u8>>,
    next: int,
    lp: int,
)
    requires
        lctx(is, fs, sh, l),
        1 <= kb.len() <= 4,
        forall|m: int| 0 <= m < cs.len() ==> 1 <= (#[trigger] cs[m]).len() <= 4,
        0 <= lp < a,
        fs[lp] == hd(),
        !exit_bt(is, lp),
        at_code(is, a, key_insns(a, kb, cs, next, l.back, lp)),
        at_f(fs, a, key_f(kb, cs)),
        next == a + key_len(kb, cs),
        next < l.back,
        sub(fs[next], hd()),
    ensures
        forall|x: int| a <= x < a + key_len(kb, cs) ==> #[trigger] lok(is, fs, sh, x),
{
    let n = kb.len() as int;
    let t = a + 8 * n;
    let p0 = t + tri_len(cs, 0);
    let ck = kchk_insns(a, kb, 0, p0);
    let ad = seq![Insn::AddImm { d: 15, n: 15, imm: 1 }];
    let tr = tri_insns(t, cs, 0, l.back, lp);
    let pd = pads_insns(p0, n, 0, next);
    lemma_kchk_len(a, kb, 0, p0);
    lemma_tri_len(t, cs, 0, l.back, lp);
    lemma_pads_len(p0, n, 0, next);
    lemma_kchk_f_len(n, 0);
    lemma_tri_f_len(cs, 0);
    assert(key_insns(a, kb, cs, next, l.back, lp) == ck + ad + tr + pd);
    lemma_at_code_split(is, a, ck + ad + tr, pd);
    lemma_at_code_split(is, a, ck + ad, tr);
    lemma_at_code_split(is, a, ck, ad);
    let kf = kchk_f(n, 0);
    let tf = tri_f(cs, 0);
    let pf = same(2 * n - 1, hd());
    assert(key_f(kb, cs) == kf + seq![hd()] + tf + pf);
    lemma_at_f_split(fs, a, kf + seq![hd()] + tf, pf);
    lemma_at_f_split(fs, a, kf + seq![hd()], tf);
    lemma_at_f_split(fs, a, kf, seq![hd()]);
    lemma_same(fs, p0, 2 * n - 1, hd());
    assert(fs[a + 8 * n - 1] == hd());
    assert(fs[t] == hd()) by {
        assert(fs[t + 0] == tf[0]);
    }
    assert forall|m: int| 0 <= m < n implies fs[#[trigger] kpad(p0, m)] == hd() by {}
    lemma_kchk_cert(is, fs, sh, l, a, kb, 0, p0);
    lemma_at(is, a + 8 * n - 1, ad, 0);
    assert(lok(is, fs, sh, a + 8 * n - 1));
    lemma_tri_cert(is, fs, sh, l, t, cs, 0, lp);
    lemma_pads_cert(is, fs, sh, l, p0, n, 0, next);
    assert forall|x: int| a <= x < a + key_len(kb, cs) implies #[trigger] lok(is, fs, sh, x) by {
        if x < a + 8 * n - 1 {
        } else if x == a + 8 * n - 1 {
        } else if x < p0 {
        } else {
            assert(kpad(p0, 0) == p0);
        }
    }
}

/// The keys from `i` at `a` ([`keys_insns`]) are certified.
proof fn lemma_keys_cert(
    is: Seq<Insn>,
    fs: Seq<Facts>,
    sh: Shape,
    l: BtLay,
    a: int,
    kes: Seq<Seq<u8>>,
    cls: Seq<Seq<Seq<u8>>>,
    i: int,
    lp: int,
)
    requires
        lctx(is, fs, sh, l),
        0 <= i,
        forall|m: int| 0 <= m < kes.len() ==> 1 <= (#[trigger] kes[m]).len() <= 4,
        forall|m: int, q: int| 0 <= m < cls.len() && 0 <= q < cls[m].len() ==> 1 <= (#[trigger] cls[m][q]).len() <= 4,
        0 <= lp < a,
        fs[lp] == hd(),
        !exit_bt(is, lp),
        at_code(is, a, keys_insns(a, kes, cls, i, l.back, lp, b3_pc())),
        at_f(fs, a, keys_f(kes, cls, i)),
        a + keys_len(kes, cls, i) <= l.back,
    ensures
        forall|x: int| a <= x < a + keys_len(kes, cls, i) ==> #[trigger] lok(is, fs, sh, x),
    decreases kes.len() - i,
{
    lemma_keys_len(kes, cls, i);
    if i >= kes.len() || i >= cls.len() {
        lemma_at(is, a, seq![b_to(a, b3_pc())], 0);
        assert(fs[a + 0] == hd());
        lemma_br(a, b3_pc());
        assert(lok(is, fs, sh, a));
        assert forall|x: int| a <= x < a + keys_len(kes, cls, i) implies #[trigger] lok(is, fs, sh, x) by {}
        return;
    }
    let kb = kes[i];
    let cs = cls[i];
    let next = a + key_len(kb, cs);
    lemma_key_len(a, kb, cs, next, l.back, lp);
    lemma_keys_len(kes, cls, i + 1);
    lemma_keys_f_len(kes, cls, i + 1);
    lemma_at_code_split(is, a, key_insns(a, kb, cs, next, l.back, lp), keys_insns(next, kes, cls, i + 1, l.back, lp, b3_pc()));
    let kf = key_f(kb, cs);
    assert(kf.len() == key_len(kb, cs)) by {
        lemma_kchk_f_len(kb.len() as int, 0);
        lemma_tri_f_len(cs, 0);
    }
    lemma_at_f_split(fs, a, kf, keys_f(kes, cls, i + 1));
    assert(fs[next + 0] == hd());
    assert forall|q: int| 0 <= q < cs.len() implies 1 <= (#[trigger] cs[q]).len() <= 4 by {
        assert(1 <= cls[i][q].len() <= 4);
    }
    lemma_key_cert(is, fs, sh, l, a, kb, cs, next, lp);
    lemma_keys_cert(is, fs, sh, l, next, kes, cls, i + 1, lp);
}

/// The facts of the wide loop at `lp` ([`refw_loop_insns`]): BT-ref-iU's
/// loop's with the bail class (`btcert::refi_loop_f`), the loop head's at
/// the jump over the wide block, then the keys'.
pub(crate) open spec fn refw_loop_f(tk: bool, kes: Seq<Seq<u8>>, cls: Seq<Seq<Seq<u8>>>) -> Seq<Facts> {
    refw_head33_f(tk) + keys_f(kes, cls, 0)
}

/// The wide loop's first 33 words (37 under Turkish casing): BT-ref-iU's
/// loop with the wide bail check, and the jump over the wide block to
/// `end`.
pub(crate) open spec fn refw_head33(lp: int, l: BtLay, end: int, tk: bool) -> Seq<Insn> {
    let o = tko(tk);
    refw_hd6(lp, l, tk) + refw_bail_insns(lp + 6, refw_kp(lp, tk), tk) + refi_cmp_insns(lp + 21 + o, lp, l) + seq![
        b_to(lp + 32 + o, end),
    ]
}

/// The facts of [`refw_head33`]: BT-ref-iU's loop's, and under Turkish
/// casing the facts after the group's unit's first compare at its four
/// words.
pub(crate) open spec fn refw_head33_f(tk: bool) -> Seq<Facts> {
    if tk {
        let lu = Facts { lt: true, l15: true, ..hd() };
        Seq::new(
            37,
            |j: int|
                if j <= 2 {
                    hd()
                } else if j == 3 {
                    fcf(hd())
                } else if j == 4 {
                    Facts { lt: true, ..hd() }
                } else if j == 5 {
                    Facts { lt: true, f151: true, ..hd() }
                } else if j < 25 {
                    if j == 6 || j == 13 || j == 16 {
                        lu
                    } else {
                        fu(lu)
                    }
                } else if j == 25 {
                    lu
                } else if j == 26 {
                    Facts { u10: true, ..lu }
                } else if j == 27 {
                    Facts { u10: true, u11: true, ..lu }
                } else if j == 28 {
                    Facts { k10: true, u11: true, ..lu }
                } else if j == 29 {
                    Facts { u11: true, ..lu }
                } else if j == 30 {
                    Facts { k11: true, ..lu }
                } else if j <= 33 {
                    lu
                } else if j <= 35 {
                    Facts { nz: true, inc: true, ..hd() }
                } else {
                    hd()
                },
        )
    } else {
        refi_loop_f(true) + seq![hd()]
    }
}

/// [`refw_bail_insns`] without Turkish casing, as one sequence.
pub(crate) open spec fn bail_flat(a: int, w: int) -> Seq<Insn> {
    seq![
        Insn::LdrbSubject { t: 9, m: 15 },
        Insn::CmpImm { n: 9, imm: 0x80 },
        bc(a + 2, Cond::Hs, w),
        Insn::LdrbSubject { t: 9, m: 2 },
        Insn::CmpImm { n: 9, imm: 0x80 },
        bc(a + 5, Cond::Lo, a + 15),
        Insn::LdrbSubject { t: 9, m: 15 },
        Insn::CmpImm { n: 9, imm: 0x4b },
        bc(a + 8, Cond::Eq, b3_pc()),
        Insn::CmpImm { n: 9, imm: 0x6b },
        bc(a + 10, Cond::Eq, b3_pc()),
        Insn::CmpImm { n: 9, imm: 0x53 },
        bc(a + 12, Cond::Eq, b3_pc()),
        Insn::CmpImm { n: 9, imm: 0x73 },
        bc(a + 14, Cond::Eq, b3_pc()),
    ]
}

/// [`refw_bail_insns`] under Turkish casing, as one sequence.
pub(crate) open spec fn bail_flat_t(a: int, w: int) -> Seq<Insn> {
    seq![
        Insn::LdrbSubject { t: 9, m: 15 },
        Insn::CmpImm { n: 9, imm: 0x80 },
        bc(a + 2, Cond::Hs, w),
        Insn::CmpImm { n: 9, imm: 0x49 },
        bc(a + 4, Cond::Eq, w),
        Insn::CmpImm { n: 9, imm: 0x69 },
        bc(a + 6, Cond::Eq, w),
        Insn::LdrbSubject { t: 9, m: 2 },
        Insn::CmpImm { n: 9, imm: 0x80 },
        bc(a + 9, Cond::Lo, a + 19),
        Insn::LdrbSubject { t: 9, m: 15 },
        Insn::CmpImm { n: 9, imm: 0x4b },
        bc(a + 12, Cond::Eq, b3_pc()),
        Insn::CmpImm { n: 9, imm: 0x6b },
        bc(a + 14, Cond::Eq, b3_pc()),
        Insn::CmpImm { n: 9, imm: 0x53 },
        bc(a + 16, Cond::Eq, b3_pc()),
        Insn::CmpImm { n: 9, imm: 0x73 },
        bc(a + 18, Cond::Eq, b3_pc()),
    ]
}

/// [`refw_head33`] as the flat sequences the certificate's per-word
/// lemmas read.
proof fn lemma_head33_flat(lp: int, l: BtLay, end: int, tk: bool)
    requires
        l.bail,
    ensures
        !tk ==> refw_head33(lp, l, end, tk) == refi_head_insns(lp, l) + bail_flat(lp + 6, lp + 33) + refi_cmp_insns(
            lp + 21,
            lp,
            l,
        ) + seq![b_to(lp + 32, end)],
        tk ==> refw_head33(lp, l, end, tk) == refw_hd6(lp, l, true) + bail_flat_t(lp + 6, lp + 37) + refi_cmp_insns(
            lp + 25,
            lp,
            l,
        ) + seq![b_to(lp + 36, end)],
{
    let a = lp + 6;
    if tk {
        assert(refw_bail_insns(a, lp + 37, true) =~= bail_flat_t(a, lp + 37));
    } else {
        assert(refw_hd6(lp, l, false) =~= refi_head_insns(lp, l));
        assert(refw_bail_insns(a, lp + 33, false) =~= bail_flat(a, lp + 33));
    }
}

/// The wide loop's word `j` below 33 (37 under Turkish casing) is
/// certified, as BT-ref-iU's loop's (`btcert::lemma_refi_loop_at`), but
/// that the bail check's first `b.hs`, and under Turkish casing `I`'s and
/// `i`'s `b.eq`, go to the wide block at [`refw_kp`].
proof fn lemma_refw_loop_at(is: Seq<Insn>, fs: Seq<Facts>, sh: Shape, l: BtLay, lp: int, end: int, tk: bool, j: int)
    requires
        lctx(is, fs, sh, l),
        l.bail,
        0 <= lp,
        0 <= j < 33 + tko(tk),
        refw_kp(lp, tk) < end <= l.back,
        sub(fs[end], hd()),
        fs[refw_kp(lp, tk)] == hd(),
        fs[lp + 32 + tko(tk)] == hd(),
        is[lp + j] == refw_head33(lp, l, end, tk)[j],
        fs[lp + j] == refw_head33_f(tk)[j],
        j + 1 < 33 + tko(tk) ==> fs[lp + j + 1] == refw_head33_f(tk)[j + 1],
        fs[lp] == hd(),
        fs[lp + 21 + tko(tk)] == refi_loop_f(true)[21],
    ensures
        lok(is, fs, sh, lp + j),
{
    lemma_head33_flat(lp, l, end, tk);
    if tk {
        lemma_refw_loop_at_t(is, fs, sh, l, lp, end, j);
    } else {
        lemma_refw_loop_at_0(is, fs, sh, l, lp, end, j);
    }
}

/// [`lemma_refw_loop_at`] without Turkish casing.
#[verifier::spinoff_prover]
proof fn lemma_refw_loop_at_0(is: Seq<Insn>, fs: Seq<Facts>, sh: Shape, l: BtLay, lp: int, end: int, j: int)
    requires
        lctx(is, fs, sh, l),
        l.bail,
        0 <= lp,
        0 <= j < 33,
        lp + 33 < end <= l.back,
        sub(fs[end], hd()),
        fs[lp + 33] == hd(),
        fs[lp + 32] == hd(),
        is[lp + j] == (refi_head_insns(lp, l) + bail_flat(lp + 6, lp + 33) + refi_cmp_insns(lp + 21, lp, l) + seq![
            b_to(lp + 32, end),
        ])[j],
        fs[lp + j] == (refi_loop_f(true) + seq![hd()])[j],
        j + 1 < 33 ==> fs[lp + j + 1] == (refi_loop_f(true) + seq![hd()])[j + 1],
        fs[lp] == hd(),
        fs[lp + 21] == refi_loop_f(true)[21],
    ensures
        lok(is, fs, sh, lp + j),
{
    lemma_br(lp + 1, lp + 32);
    lemma_br(lp + 3, l.back);
    lemma_br(lp + 5, l.back);
    lemma_br(lp + 8, lp + 33);
    lemma_br(lp + 11, lp + 21);
    lemma_br(lp + 14, b3_pc());
    lemma_br(lp + 16, b3_pc());
    lemma_br(lp + 18, b3_pc());
    lemma_br(lp + 20, b3_pc());
    lemma_br(lp + 28, l.back);
    lemma_br(lp + 31, lp);
    lemma_br(lp + 32, end);
}

/// [`lemma_refw_loop_at`] under Turkish casing: the bail check's four more
/// words, `I`'s and `i`'s `b.eq` to the wide block at `lp + 37`, the rest
/// four on.
proof fn lemma_refw_loop_at_t(is: Seq<Insn>, fs: Seq<Facts>, sh: Shape, l: BtLay, lp: int, end: int, j: int)
    requires
        lctx(is, fs, sh, l),
        l.bail,
        0 <= lp,
        0 <= j < 37,
        lp + 37 < end <= l.back,
        sub(fs[end], hd()),
        fs[lp + 37] == hd(),
        fs[lp + 36] == hd(),
        is[lp + j] == head37(lp, l, end)[j],
        fs[lp + j] == refw_head33_f(true)[j],
        j + 1 < 37 ==> fs[lp + j + 1] == refw_head33_f(true)[j + 1],
        fs[lp] == hd(),
        fs[lp + 25] == refi_loop_f(true)[21],
    ensures
        lok(is, fs, sh, lp + j),
{
    if j < 19 {
        lemma_refw_loop_at_t1(is, fs, sh, l, lp, end, j);
    } else {
        lemma_refw_loop_at_t2(is, fs, sh, l, lp, end, j);
    }
}

/// The Turkish loop's 37 words.
pub(crate) open spec fn head37(lp: int, l: BtLay, end: int) -> Seq<Insn> {
    refw_hd6(lp, l, true) + bail_flat_t(lp + 6, lp + 37) + refi_cmp_insns(lp + 25, lp, l) + seq![b_to(lp + 36, end)]
}

/// [`lemma_refw_loop_at_t`] below word 19.
#[verifier::spinoff_prover]
proof fn lemma_refw_loop_at_t1(is: Seq<Insn>, fs: Seq<Facts>, sh: Shape, l: BtLay, lp: int, end: int, j: int)
    requires
        lctx(is, fs, sh, l),
        l.bail,
        0 <= lp,
        0 <= j < 19,
        lp + 37 < end <= l.back,
        fs[lp + 37] == hd(),
        fs[lp + 36] == hd(),
        is[lp + j] == head37(lp, l, end)[j],
        fs[lp + j] == refw_head33_f(true)[j],
        fs[lp + j + 1] == refw_head33_f(true)[j + 1],
        fs[lp] == hd(),
        fs[lp + 25] == refi_loop_f(true)[21],
    ensures
        lok(is, fs, sh, lp + j),
{
    lemma_br(lp + 1, lp + 36);
    lemma_br(lp + 3, l.back);
    lemma_br(lp + 5, l.back);
    lemma_br(lp + 8, lp + 37);
    lemma_br(lp + 10, lp + 37);
    lemma_br(lp + 12, lp + 37);
    lemma_br(lp + 15, lp + 25);
    lemma_br(lp + 18, b3_pc());
}

/// [`lemma_refw_loop_at_t`] from word 19.
#[verifier::spinoff_prover]
proof fn lemma_refw_loop_at_t2(is: Seq<Insn>, fs: Seq<Facts>, sh: Shape, l: BtLay, lp: int, end: int, j: int)
    requires
        lctx(is, fs, sh, l),
        l.bail,
        0 <= lp,
        19 <= j < 37,
        lp + 37 < end <= l.back,
        sub(fs[end], hd()),
        is[lp + j] == head37(lp, l, end)[j],
        fs[lp + j] == refw_head33_f(true)[j],
        j + 1 < 37 ==> fs[lp + j + 1] == refw_head33_f(true)[j + 1],
        fs[lp] == hd(),
    ensures
        lok(is, fs, sh, lp + j),
{
    lemma_br(lp + 20, b3_pc());
    lemma_br(lp + 22, b3_pc());
    lemma_br(lp + 24, b3_pc());
    lemma_br(lp + 32, l.back);
    lemma_br(lp + 35, lp);
    lemma_br(lp + 36, end);
}

/// The wide loop at `lp` is certified, given the facts at the template's
/// end.
#[verifier::spinoff_prover]
pub(crate) proof fn lemma_refw_loop_cert(
    is: Seq<Insn>,
    fs: Seq<Facts>,
    sh: Shape,
    l: BtLay,
    lp: int,
    tk: bool,
    kes: Seq<Seq<u8>>,
    cls: Seq<Seq<Seq<u8>>>,
)
    requires
        lctx(is, fs, sh, l),
        l.bail,
        0 <= lp,
        forall|m: int| 0 <= m < kes.len() ==> 1 <= (#[trigger] kes[m]).len() <= 4,
        forall|m: int, q: int| 0 <= m < cls.len() && 0 <= q < cls[m].len() ==> 1 <= (#[trigger] cls[m][q]).len() <= 4,
        at_code(is, lp, refw_loop_insns(lp, l, tk, kes, cls)),
        at_f(fs, lp, refw_loop_f(tk, kes, cls)),
        refw_end(lp, tk, kes, cls) <= l.back,
        sub(fs[refw_end(lp, tk, kes, cls)], hd()),
    ensures
        refw_loop_f(tk, kes, cls).len() == refw_loop_insns(lp, l, tk, kes, cls).len() == refw_end(lp, tk, kes, cls) - lp,
        forall|pc: int| lp <= pc < refw_end(lp, tk, kes, cls) ==> #[trigger] lok(is, fs, sh, pc),
{
    hide(lok);
    hide(sub);
    hide(lctx);
    let o = tko(tk);
    let kp = refw_kp(lp, tk);
    let end = refw_end(lp, tk, kes, cls);
    let h33 = refw_head33(lp, l, end, tk);
    let f33 = refw_head33_f(tk);
    let kz = keys_insns(kp, kes, cls, 0, l.back, lp, b3_pc());
    let kf = keys_f(kes, cls, 0);
    lemma_keys_len(kes, cls, 0);
    lemma_keys_f_len(kes, cls, 0);
    lemma_keys_ilen(kp, kes, cls, 0, l.back, lp, b3_pc());
    assert(refw_bail_insns(lp + 6, kp, tk).len() == 15 + o);
    assert(h33.len() == 33 + o);
    assert(f33.len() == 33 + o);
    assert(refw_loop_insns(lp, l, tk, kes, cls) == h33 + kz);
    assert(refw_loop_f(tk, kes, cls) == f33 + kf);
    lemma_at_code_split(is, lp, h33, kz);
    lemma_at_f_split(fs, lp, f33, kf);
    assert(fs[kp] == hd()) by {
        assert(fs[kp + 0] == kf[0]);
    }
    assert(fs[lp + 0] == f33[0]);
    assert(!exit_bt(is, lp)) by {
        lemma_at(is, lp, h33, 0);
    }
    lemma_refw_head_cert(is, fs, sh, l, lp, tk, end);
    lemma_keys_cert(is, fs, sh, l, kp, kes, cls, 0, lp);
    assert forall|pc: int| lp <= pc < end implies #[trigger] lok(is, fs, sh, pc) by {
        if pc < kp {
            assert(lok(is, fs, sh, lp + (pc - lp)));
        }
    }
}

/// [`lemma_refw_loop_cert`]'s head: each of [`refw_head33`]'s words at
/// `lp` is certified.
#[verifier::spinoff_prover]
proof fn lemma_refw_head_cert(is: Seq<Insn>, fs: Seq<Facts>, sh: Shape, l: BtLay, lp: int, tk: bool, end: int)
    requires
        lctx(is, fs, sh, l),
        l.bail,
        0 <= lp,
        refw_kp(lp, tk) < end <= l.back,
        sub(fs[end], hd()),
        fs[refw_kp(lp, tk)] == hd(),
        refw_head33(lp, l, end, tk).len() == 33 + tko(tk),
        refw_head33_f(tk).len() == 33 + tko(tk),
        at_code(is, lp, refw_head33(lp, l, end, tk)),
        at_f(fs, lp, refw_head33_f(tk)),
    ensures
        forall|j: int| 0 <= j < 33 + tko(tk) ==> #[trigger] lok(is, fs, sh, lp + j),
{
    let o = tko(tk);
    let h33 = refw_head33(lp, l, end, tk);
    let f33 = refw_head33_f(tk);
    assert(fs[lp + 0] == f33[0]);
    if tk {
        assert(fs[lp + 25] == f33[25]);
        assert(fs[lp + 36] == f33[36]);
        assert(f33[25] == refi_loop_f(true)[21]);
        assert(f33[36] == hd());
    } else {
        assert(fs[lp + 21] == f33[21]);
        assert(fs[lp + 32] == f33[32]);
        assert(f33[21] == refi_loop_f(true)[21]);
        assert(f33[32] == hd());
    }
    assert forall|j: int| 0 <= j < 33 + o implies #[trigger] lok(is, fs, sh, lp + j) by {
        lemma_at(is, lp, h33, j);
        assert(fs[lp + j] == f33[j]);
        if j + 1 < 33 + o {
            assert(fs[lp + (j + 1)] == f33[j + 1]);
        }
        lemma_refw_loop_at(is, fs, sh, l, lp, end, tk, j);
    }
}

/// [`keys_insns`]' length.
proof fn lemma_keys_ilen(a: int, kes: Seq<Seq<u8>>, cls: Seq<Seq<Seq<u8>>>, i: int, back: int, fin: int, bail: int)
    requires
        forall|m: int| 0 <= m < kes.len() ==> 1 <= (#[trigger] kes[m]).len(),
    ensures
        keys_insns(a, kes, cls, i, back, fin, bail).len() == keys_len(kes, cls, i),
    decreases kes.len() - i,
{
    if !(i < 0 || i >= kes.len() || i >= cls.len()) {
        let next = a + key_len(kes[i], cls[i]);
        lemma_key_len(a, kes[i], cls[i], next, back, fin);
        lemma_keys_ilen(next, kes, cls, i + 1, back, fin, bail);
    }
}


// ---- JS7: what a pattern can put in the words ----

proof fn lemma_hi(x: u8)
    by (bit_vector)
    ensures
        0x80 <= (0x80u8 | x),
        0x80 <= (0xC0u8 | x),
        0x80 <= (0xE0u8 | x),
        0x80 <= (0xF0u8 | x),
{
}

/// A scalar at or above U+0080 encodes to units at or above 0x80.
pub(crate) proof fn lemma_enc_wide(c: u32)
    requires
        is_scalar(c),
        0x80 <= c,
    ensures
        2 <= encode_scalar(c).len() <= 4,
        forall|i: int| 0 <= i < encode_scalar(c).len() ==> 0x80 <= #[trigger] encode_scalar(c)[i],
{
    lemma_hi(((c >> 6) & 0x1F) as u8);
    lemma_hi(((c >> 12) & 0x0F) as u8);
    lemma_hi(((c >> 18) & 0x7) as u8);
    lemma_hi((c & 0x3F) as u8);
    lemma_hi(((c >> 6) & 0x3F) as u8);
    lemma_hi(((c >> 12) & 0x3F) as u8);
}

/// Every unit of every candidate of `cs` is at or above 0x80.
pub(crate) open spec fn wide_cands(cs: Seq<Seq<u8>>) -> bool {
    forall|m: int, i: int| 0 <= m < cs.len() && 0 <= i < cs[m].len() ==> kunit(#[trigger] cs[m][i])
}

/// A unit the compare's keys and classes put in a `cmp w9`: at or above
/// 0x80 (`templates::wide_unit`), or under Turkish casing `I` or `i`
/// (`templates::cmp_const`, BT-ref-tk).
pub(crate) open spec fn kunit(u: u8) -> bool {
    0x80 <= u || u == 0x49 || u == 0x69
}

/// A scalar below U+0080 encodes to itself.
proof fn lemma_enc_ascii(c: u32)
    requires
        c < 0x80,
    ensures
        encode_scalar(c) == seq![c as u8],
{
    assert((c & 0x7F) == c) by (bit_vector)
        requires
            c < 0x80,
    ;
}

/// A key's encoding's units, and its class's members', are [`kunit`]s.
proof fn lemma_ckey_units(d: u32, tk: bool)
    requires
        ckey(d, tk),
    ensures
        forall|i: int| 0 <= i < encode_scalar(d).len() ==> kunit(#[trigger] encode_scalar(d)[i]),
        forall|m: int, i: int|
            0 <= m < kclass(d, tk).len() && 0 <= i < encode_scalar(kclass(d, tk)[m]).len() ==> kunit(
                #[trigger] encode_scalar(kclass(d, tk)[m])[i],
            ),
{
    let ms = kclass(d, tk);
    if wkey(d) {
        lemma_enc_wide(d);
    } else {
        lemma_enc_ascii(d);
    }
    assert forall|m: int, i: int| 0 <= m < ms.len() && 0 <= i < encode_scalar(ms[m]).len() implies kunit(
        #[trigger] encode_scalar(ms[m])[i],
    ) by {
        let x = ms[m];
        if x < 0x80 {
            assert(x == 0x49 || x == 0x69) by {
                if !(tk && (d == 0x49 || d == 0x69 || d == 0x130 || d == 0x131)) {
                    assert(wkey(d));
                    assert(0x80 <= wclass(d)[m]);
                }
            }
            lemma_enc_ascii(x);
        } else {
            assert(is_scalar(x)) by {
                if !(tk && (d == 0x49 || d == 0x69 || d == 0x130 || d == 0x131)) {
                    assert(wkey(d));
                    assert(is_scalar(wclass(d)[m]));
                }
            }
            lemma_enc_wide(x);
        }
    }
}

/// The dispatch from candidate `i` compares with candidates' units.
proof fn lemma_dsp_lowered(d: int, cs: Seq<Seq<u8>>, j: int, i: int, k: int, c: super::btenc::Ctx)
    requires
        wide_cands(cs),
        forall|m: int| 0 <= m < cs.len() ==> 0 <= j < (#[trigger] cs[m]).len(),
    ensures
        super::btlowered::lowered(dsp_insns(d, cs, j, i, k), c),
    decreases cs.len() - i,
{
    if !(i < 0 || i >= cs.len()) {
        let h = seq![Insn::CmpImm { n: 9, imm: cs[i][j] as u32 }, bc(d + 1, Cond::Eq, kaddr(k, cs, j, i))];
        assert(kunit(cs[i][j]));
        assert(super::templates::cmp_const(cs[i][j] as u32));
        assert(super::btlowered::lowered(h, c));
        lemma_dsp_lowered(d + 2, cs, j, i + 1, k, c);
        super::btlowered::lemma_cat(h, dsp_insns(d + 2, cs, j, i + 1, k), c);
    }
}

/// JS7 of the trie: its immediates are its candidates' units.
proof fn lemma_tri_lowered(a: int, cs: Seq<Seq<u8>>, j: int, back: int, fin: int, c: super::btenc::Ctx)
    requires
        tw(cs, j),
        0 <= j,
        wide_cands(cs),
    ensures
        super::btlowered::lowered(tri_insns(a, cs, j, back, fin), c),
    decreases 5 - j, 1int,
{
    if cs.len() == 0 || j > 4 || cs[0].len() <= j {
        assert(super::btlowered::lowered(tri_insns(a, cs, j, back, fin), c));
        return;
    }
    let d = a + 4;
    let k = d + 2 * cs.len() + 1;
    let h = seq![Insn::CmpX2X1, bc(a + 1, Cond::Hs, back), Insn::LdrbSubject { t: 9, m: 2 }, Insn::AddX2];
    let ds = dsp_insns(d, cs, j, 0, k);
    let tl = seq![b_to(d + 2 * cs.len(), back)];
    let ks = kids_insns(k, cs, j, 0, back, fin);
    assert(tri_insns(a, cs, j, back, fin) == h + ds + tl + ks);
    lemma_tw_long(cs, j);
    assert(super::btlowered::lowered(h, c));
    lemma_dsp_lowered(d, cs, j, 0, k, c);
    assert(super::btlowered::lowered(tl, c));
    lemma_kids_lowered(k, cs, j, 0, back, fin, c);
    super::btlowered::lemma_cat(h, ds, c);
    super::btlowered::lemma_cat(h + ds, tl, c);
    super::btlowered::lemma_cat(h + ds + tl, ks, c);
}

/// JS7 of the trie's children from `i`.
proof fn lemma_kids_lowered(k: int, cs: Seq<Seq<u8>>, j: int, i: int, back: int, fin: int, c: super::btenc::Ctx)
    requires
        tw(cs, j),
        0 <= j,
        wide_cands(cs),
    ensures
        super::btlowered::lowered(kids_insns(k, cs, j, i, back, fin), c),
    decreases 5 - j, 0int, cs.len() - i,
{
    if !(i < 0 || i >= cs.len() || j < 0 || j > 4) {
        let f = pick(cs, j, cs[i][j]);
        lemma_pick(cs, j, cs[i][j]);
        lemma_pick_tw(cs, j, cs[i][j]);
        assert forall|m: int, q: int| 0 <= m < f.len() && 0 <= q < f[m].len() implies kunit(#[trigger] f[m][q]) by {
            assert(cs.contains(f[m]));
            let b = choose|b: int| 0 <= b < cs.len() && cs[b] == f[m];
            assert(cs[b][q] == f[m][q]);
        }
        lemma_tri_lowered(k, f, j + 1, back, fin, c);
        lemma_kids_lowered(k + tri_len(f, j + 1), cs, j, i + 1, back, fin, c);
        super::btlowered::lemma_cat(
            tri_insns(k, f, j + 1, back, fin),
            kids_insns(k + tri_len(f, j + 1), cs, j, i + 1, back, fin),
            c,
        );
    } else {
        assert(super::btlowered::lowered(kids_insns(k, cs, j, i, back, fin), c));
    }
}

/// JS7 of a key's compares: the key's units.
proof fn lemma_kchk_lowered(a: int, kb: Seq<u8>, j: int, p0: int, c: super::btenc::Ctx)
    requires
        forall|i: int| 0 <= i < kb.len() ==> kunit(#[trigger] kb[i]),
    ensures
        super::btlowered::lowered(kchk_insns(a, kb, j, p0), c),
    decreases kb.len() - j,
{
    if !(j < 0 || j >= kb.len()) {
        let pd = kpad(p0, j);
        let h: Seq<Insn> = if j == 0 {
            seq![]
        } else {
            seq![Insn::AddImm { d: 15, n: 15, imm: 1 }]
        };
        let b = a + h.len();
        let body = seq![
            Insn::CmpReg { n: 15, m: 14 },
            bc(b + 1, Cond::Hs, pd),
            Insn::CmpReg { n: 15, m: 1 },
            bc(b + 3, Cond::Hs, pd),
            Insn::LdrbSubject { t: 9, m: 15 },
            Insn::CmpImm { n: 9, imm: kb[j] as u32 },
            bc(b + 6, Cond::Ne, pd),
        ];
        assert(kchk_insns(a, kb, j, p0) == h + body + kchk_insns(b + 7, kb, j + 1, p0));
        assert(kunit(kb[j]));
        assert(super::templates::cmp_const(kb[j] as u32));
        assert(super::btlowered::lowered(h, c));
        assert(super::btlowered::lowered(body, c));
        lemma_kchk_lowered(b + 7, kb, j + 1, p0, c);
        super::btlowered::lemma_cat(h, body, c);
        super::btlowered::lemma_cat(h + body, kchk_insns(b + 7, kb, j + 1, p0), c);
    }
}

/// The pads carry no compare.
proof fn lemma_pads_lowered(p0: int, n: int, j: int, next: int, c: super::btenc::Ctx)
    ensures
        super::btlowered::lowered(pads_insns(p0, n, j, next), c),
    decreases n - j,
{
    if !(j < 0 || j >= n) {
        lemma_pads_lowered(p0, n, j + 1, next, c);
        if j == 0 {
            super::btlowered::lemma_cat(seq![b_to(p0, next)], pads_insns(p0, n, 1, next), c);
        } else {
            super::btlowered::lemma_cat(
                seq![Insn::SubImm { d: 15, n: 15, imm: j as u32 }, b_to(kpad(p0, j) + 1, next)],
                pads_insns(p0, n, j + 1, next),
                c,
            );
        }
    }
}

/// JS7 of the keys from `i`.
proof fn lemma_keys_lowered(
    a: int,
    tk: bool,
    ks: Seq<u32>,
    kes: Seq<Seq<u8>>,
    cls: Seq<Seq<Seq<u8>>>,
    i: int,
    back: int,
    fin: int,
    bail: int,
    c: super::btenc::Ctx,
)
    requires
        kes.len() == ks.len() && cls.len() == ks.len(),
        forall|m: int| 0 <= m < ks.len() ==> ckey(#[trigger] ks[m], tk),
        forall|m: int| 0 <= m < ks.len() ==> #[trigger] kes[m] == encode_scalar(ks[m]),
        forall|m: int| 0 <= m < ks.len() ==> #[trigger] cls[m] == encs(kclass(ks[m], tk)),
    ensures
        super::btlowered::lowered(keys_insns(a, kes, cls, i, back, fin, bail), c),
    decreases kes.len() - i,
{
    if i < 0 || i >= kes.len() || i >= cls.len() {
        assert(super::btlowered::lowered(keys_insns(a, kes, cls, i, back, fin, bail), c));
        return;
    }
    let kb = kes[i];
    let cs = cls[i];
    let n = kb.len() as int;
    let next = a + key_len(kb, cs);
    let t = a + 8 * n;
    let p0 = t + tri_len(cs, 0);
    assert(ckey(ks[i], tk));
    lemma_ckey(ks[i], tk);
    lemma_ckey_units(ks[i], tk);
    let ms = kclass(ks[i], tk);
    lemma_tri_mem(ms, seq![], 0);
    assert forall|m: int, q: int| 0 <= m < cs.len() && 0 <= q < cs[m].len() implies kunit(#[trigger] cs[m][q]) by {
        assert(cs[m] == encode_scalar(ms[m]));
        assert(kunit(encode_scalar(ms[m])[q]));
    }
    lemma_kchk_lowered(a, kb, 0, p0, c);
    lemma_tri_lowered(t, cs, 0, back, fin, c);
    lemma_pads_lowered(p0, n, 0, next, c);
    let ad = seq![Insn::AddImm { d: 15, n: 15, imm: 1 }];
    assert(super::btlowered::lowered(ad, c));
    let ck = kchk_insns(a, kb, 0, p0);
    let tr = tri_insns(t, cs, 0, back, fin);
    let pd = pads_insns(p0, n, 0, next);
    super::btlowered::lemma_cat(ck, ad, c);
    super::btlowered::lemma_cat(ck + ad, tr, c);
    super::btlowered::lemma_cat(ck + ad + tr, pd, c);
    assert(key_insns(a, kb, cs, next, back, fin) == ck + ad + tr + pd);
    lemma_keys_lowered(next, tk, ks, kes, cls, i + 1, back, fin, bail, c);
    super::btlowered::lemma_cat(key_insns(a, kb, cs, next, back, fin), keys_insns(next, kes, cls, i + 1, back, fin, bail), c);
}

/// JS7 of the wide loop: BT-ref-iU's constants (0x80, `K`, `k`, `S`,
/// `s`), under Turkish casing `I` and `i`, and the keys' and their
/// classes' units, each at or above 0x80 (`templates::wide_unit`) or
/// `I` or `i` ([`kunit`]).
pub(crate) proof fn lemma_refw_lowered(
    lp: int,
    l: BtLay,
    tk: bool,
    ks: Seq<u32>,
    kes: Seq<Seq<u8>>,
    cls: Seq<Seq<Seq<u8>>>,
    c: super::btenc::Ctx,
)
    requires
        kes.len() == ks.len() && cls.len() == ks.len(),
        forall|m: int| 0 <= m < ks.len() ==> ckey(#[trigger] ks[m], tk),
        forall|m: int| 0 <= m < ks.len() ==> #[trigger] kes[m] == encode_scalar(ks[m]),
        forall|m: int| 0 <= m < ks.len() ==> #[trigger] cls[m] == encs(kclass(ks[m], tk)),
    ensures
        super::btlowered::lowered(refw_loop_insns(lp, l, tk, kes, cls), c),
{
    let kp = refw_kp(lp, tk);
    let h = refw_head33(lp, l, kp + keys_len(kes, cls, 0), tk);
    let a = lp + 6;
    let hh = refw_hd6(lp, l, tk);
    let bh = bail_hd(a, kp);
    let bt = bail_tk(a, kp, tk);
    let tl = bail_tl(a + tko(tk));
    let cm = refi_cmp_insns(lp + 21 + tko(tk), lp, l);
    let jb = seq![b_to(lp + 32 + tko(tk), kp + keys_len(kes, cls, 0))];
    assert(h == hh + bh + bt + tl + cm + jb);
    assert(super::btlowered::lowered(hh, c)) by {
        assert forall|j: int| 0 <= j < hh.len() implies super::templates::from_program_bt(#[trigger] hh[j], c) by {}
    }
    assert(super::btlowered::lowered(bh, c)) by {
        assert forall|j: int| 0 <= j < bh.len() implies super::templates::from_program_bt(#[trigger] bh[j], c) by {}
    }
    assert(super::btlowered::lowered(bt, c)) by {
        assert forall|j: int| 0 <= j < bt.len() implies super::templates::from_program_bt(#[trigger] bt[j], c) by {}
    }
    assert(super::btlowered::lowered(tl, c)) by {
        assert forall|j: int| 0 <= j < tl.len() implies super::templates::from_program_bt(#[trigger] tl[j], c) by {}
    }
    assert(super::btlowered::lowered(cm, c)) by {
        assert forall|j: int| 0 <= j < cm.len() implies super::templates::from_program_bt(#[trigger] cm[j], c) by {}
    }
    assert(super::btlowered::lowered(jb, c)) by {
        assert forall|j: int| 0 <= j < jb.len() implies super::templates::from_program_bt(#[trigger] jb[j], c) by {}
    }
    super::btlowered::lemma_cat(hh, bh, c);
    super::btlowered::lemma_cat(hh + bh, bt, c);
    super::btlowered::lemma_cat(hh + bh + bt, tl, c);
    super::btlowered::lemma_cat(hh + bh + bt + tl, cm, c);
    super::btlowered::lemma_cat(hh + bh + bt + tl + cm, jb, c);
    lemma_keys_lowered(kp, tk, ks, kes, cls, 0, l.back, lp, b3_pc(), c);
    super::btlowered::lemma_cat(h, keys_insns(kp, kes, cls, 0, l.back, lp, b3_pc()), c);
}


// ---- The flags rule ----

/// A trie at `a` starts with a word a branch may land on.
proof fn lemma_tri_lands(is: Seq<Insn>, a: int, cs: Seq<Seq<u8>>, j: int, back: int, fin: int)
    requires
        at_code(is, a, tri_insns(a, cs, j, back, fin)),
    ensures
        super::emit::flags::lab(is, a),
{
    lemma_tri_len(a, cs, j, back, fin);
    lemma_at(is, a, tri_insns(a, cs, j, back, fin), 0);
}

/// The dispatch from candidate `i` at `d` keeps the flags rule.
proof fn lemma_dsp_flags(is: Seq<Insn>, d: int, cs: Seq<Seq<u8>>, j: int, i: int, k: int)
    requires
        0 <= i <= cs.len(),
        0 <= d,
        at_code(is, d, dsp_insns(d, cs, j, i, k)),
        d + 2 * (cs.len() - i) < 0x4_0000,
        forall|m: int| i <= m < cs.len() ==> 0 <= #[trigger] kaddr(k, cs, j, m) < 0x4_0000,
        forall|m: int| i <= m < cs.len() ==> super::emit::flags::lab(is, #[trigger] kaddr(k, cs, j, m)),
    ensures
        super::op::aflags_in(is, d, d + 2 * (cs.len() - i)),
    decreases cs.len() - i,
{
    if i >= cs.len() {
        return;
    }
    let h = seq![Insn::CmpImm { n: 9, imm: cs[i][j] as u32 }, bc(d + 1, Cond::Eq, kaddr(k, cs, j, i))];
    assert(dsp_insns(d, cs, j, i, k) == h + dsp_insns(d + 2, cs, j, i + 1, k));
    lemma_at_code_split(is, d, h, dsp_insns(d + 2, cs, j, i + 1, k));
    lemma_dsp_len(d + 2, cs, j, i + 1, k);
    lemma_at(is, d, h, 0);
    lemma_at(is, d, h, 1);
    lemma_dsp_flags(is, d + 2, cs, j, i + 1, k);
    lemma_br(d + 1, kaddr(k, cs, j, i));
    assert forall|pc: int| d <= pc < d + 2 * (cs.len() - i) implies #[trigger] super::op::aflag_at(is, pc) by {
        if pc < d + 2 {
            assert(pc == d || pc == d + 1);
        }
    }
}

/// The trie at `a` keeps the flags rule, its branches to `back`, `fin`
/// and its own words.
proof fn lemma_tri_flags(is: Seq<Insn>, a: int, cs: Seq<Seq<u8>>, j: int, back: int, fin: int)
    requires
        0 <= a,
        0 <= j,
        at_code(is, a, tri_insns(a, cs, j, back, fin)),
        a + tri_len(cs, j) < 0x4_0000,
        0 <= back < 0x4_0000,
        0 <= fin < 0x4_0000,
        super::emit::flags::lab(is, back),
        super::emit::flags::lab(is, fin),
    ensures
        super::op::aflags_in(is, a, a + tri_len(cs, j)),
    decreases 5 - j, 1int,
{
    lemma_tri_len(a, cs, j, back, fin);
    let t = tri_insns(a, cs, j, back, fin);
    if cs.len() == 0 || j > 4 || cs[0].len() <= j {
        lemma_at(is, a, t, 0);
        lemma_br(a, back);
        lemma_br(a, fin);
        assert forall|pc: int| a <= pc < a + tri_len(cs, j) implies #[trigger] super::op::aflag_at(is, pc) by {
            assert(pc == a);
        }
        return;
    }
    let d = a + 4;
    let n = cs.len() as int;
    let k = d + 2 * n + 1;
    let h = seq![Insn::CmpX2X1, bc(a + 1, Cond::Hs, back), Insn::LdrbSubject { t: 9, m: 2 }, Insn::AddX2];
    let ds = dsp_insns(d, cs, j, 0, k);
    let tl = seq![b_to(d + 2 * n, back)];
    let ks = kids_insns(k, cs, j, 0, back, fin);
    assert(t == h + ds + tl + ks);
    lemma_dsp_len(d, cs, j, 0, k);
    lemma_kids_len(k, cs, j, 0, back, fin);
    lemma_at_code_split(is, a, h + ds + tl, ks);
    lemma_at_code_split(is, a, h + ds, tl);
    lemma_at_code_split(is, a, h, ds);
    lemma_at(is, a, h, 0);
    lemma_at(is, a, h, 1);
    lemma_at(is, a, h, 2);
    lemma_at(is, a, h, 3);
    lemma_br(a + 1, back);
    assert forall|m: int| 0 <= m < n implies 0 <= #[trigger] kaddr(k, cs, j, m) < 0x4_0000 && super::emit::flags::lab(
        is,
        kaddr(k, cs, j, m),
    ) by {
        lemma_kids_mono(cs, j, 0, m);
        lemma_kids_mono(cs, j, m, m + 1);
        lemma_tri_len(0, pick(cs, j, cs[m][j]), j + 1, 0, 0);
        assert(kids_len(cs, j, m) == tri_len(pick(cs, j, cs[m][j]), j + 1) + kids_len(cs, j, m + 1));
        lemma_kid_at(is, k, cs, j, 0, m, back, fin);
        lemma_tri_lands(is, kaddr(k, cs, j, m), pick(cs, j, cs[m][j]), j + 1, back, fin);
    }
    lemma_dsp_flags(is, d, cs, j, 0, k);
    lemma_at(is, a + h.len() + ds.len(), tl, 0);
    lemma_br(d + 2 * n, back);
    assert(super::op::aflag_at(is, d + 2 * n));
    lemma_kids_flags(is, k, cs, j, back, fin);
    assert forall|pc: int| a <= pc < a + tri_len(cs, j) implies #[trigger] super::op::aflag_at(is, pc) by {
        if pc < a + 4 {
            assert(pc == a || pc == a + 1 || pc == a + 2 || pc == a + 3);
        }
    }
}

/// The trie node's children from `k` keep the flags rule.
proof fn lemma_kids_flags(is: Seq<Insn>, k: int, cs: Seq<Seq<u8>>, j: int, back: int, fin: int)
    requires
        0 <= k,
        0 <= j < 5,
        at_code(is, k, kids_insns(k, cs, j, 0, back, fin)),
        k + kids_len(cs, j, 0) < 0x4_0000,
        0 <= back < 0x4_0000,
        0 <= fin < 0x4_0000,
        super::emit::flags::lab(is, back),
        super::emit::flags::lab(is, fin),
    ensures
        super::op::aflags_in(is, k, k + kids_len(cs, j, 0)),
    decreases 5 - j, 0int,
{
    assert forall|x: int| k <= x < k + kids_len(cs, j, 0) implies #[trigger] super::op::aflag_at(is, x) by {
        if cs.len() == 0 {
            assert(kids_len(cs, j, 0) == 0);
        }
        let m = lemma_kid_of(k, cs, j, 0, x);
        lemma_kid_at(is, k, cs, j, 0, m, back, fin);
        let f = pick(cs, j, cs[m][j]);
        lemma_kids_mono(cs, j, 0, m);
        lemma_kids_mono(cs, j, m, m + 1);
        assert(kids_len(cs, j, m) == tri_len(f, j + 1) + kids_len(cs, j, m + 1));
        lemma_tri_flags(is, kaddr(k, cs, j, m), f, j + 1, back, fin);
    }
}

/// A key's compares from unit `j` keep the flags rule, each `b.cond` after
/// its compare, to its pad.
proof fn lemma_kchk_flags(is: Seq<Insn>, a: int, kb: Seq<u8>, j: int, p0: int)
    requires
        0 <= j <= kb.len() <= 4,
        0 <= a,
        at_code(is, a, kchk_insns(a, kb, j, p0)),
        a + 8 * (kb.len() - j) < 0x4_0000,
        0 <= p0,
        p0 + 2 * kb.len() < 0x4_0000,
        forall|m: int| 0 <= m < kb.len() ==> super::emit::flags::lab(is, #[trigger] kpad(p0, m)),
    ensures
        super::op::aflags_in(is, a, a + kchk_insns(a, kb, j, p0).len()),
    decreases kb.len() - j,
{
    if j >= kb.len() {
        return;
    }
    let pd = kpad(p0, j);
    let h: Seq<Insn> = if j == 0 {
        seq![]
    } else {
        seq![Insn::AddImm { d: 15, n: 15, imm: 1 }]
    };
    let b = a + h.len();
    let body = seq![
        Insn::CmpReg { n: 15, m: 14 },
        bc(b + 1, Cond::Hs, pd),
        Insn::CmpReg { n: 15, m: 1 },
        bc(b + 3, Cond::Hs, pd),
        Insn::LdrbSubject { t: 9, m: 15 },
        Insn::CmpImm { n: 9, imm: kb[j] as u32 },
        bc(b + 6, Cond::Ne, pd),
    ];
    let rest = kchk_insns(b + 7, kb, j + 1, p0);
    assert(kchk_insns(a, kb, j, p0) == h + body + rest);
    lemma_kchk_len(b + 7, kb, j + 1, p0);
    lemma_at_code_split(is, a, h + body, rest);
    lemma_at_code_split(is, a, h, body);
    lemma_kchk_flags(is, b + 7, kb, j + 1, p0);
    if j > 0 {
        lemma_at(is, a, h, 0);
    }
    lemma_at(is, b, body, 0);
    lemma_at(is, b, body, 1);
    lemma_at(is, b, body, 2);
    lemma_at(is, b, body, 3);
    lemma_at(is, b, body, 4);
    lemma_at(is, b, body, 5);
    lemma_at(is, b, body, 6);
    lemma_br(b + 1, pd);
    lemma_br(b + 3, pd);
    lemma_br(b + 6, pd);
    assert forall|x: int| a <= x < a + kchk_insns(a, kb, j, p0).len() implies #[trigger] super::op::aflag_at(is, x) by {
        if x < b + 7 {
            assert(x == a || x == b || x == b + 1 || x == b + 2 || x == b + 3 || x == b + 4 || x == b + 5 || x == b + 6);
        }
    }
}

/// A key's pads from unit `j` keep the flags rule, and a branch may land
/// on each.
proof fn lemma_pads_flags(is: Seq<Insn>, p0: int, n: int, j: int, next: int)
    requires
        0 <= j <= n <= 4,
        0 <= p0,
        at_code(is, kpad(p0, j), pads_insns(p0, n, j, next)),
        p0 + 2 * n < 0x4_0000,
        0 <= next < 0x4_0000,
        super::emit::flags::lab(is, next),
    ensures
        super::op::aflags_in(is, kpad(p0, j), p0 + 2 * n - 1),
        forall|m: int| j <= m < n ==> super::emit::flags::lab(is, #[trigger] kpad(p0, m)),
    decreases n - j,
{
    if j >= n {
        return;
    }
    if j == 0 {
        let h = seq![b_to(p0, next)];
        assert(pads_insns(p0, n, 0, next) == h + pads_insns(p0, n, 1, next));
        lemma_at_code_split(is, p0, h, pads_insns(p0, n, 1, next));
        lemma_at(is, p0, h, 0);
        lemma_br(p0, next);
        lemma_pads_flags(is, p0, n, 1, next);
        assert(super::op::aflag_at(is, p0));
    } else {
        let q = kpad(p0, j);
        let h = seq![Insn::SubImm { d: 15, n: 15, imm: j as u32 }, b_to(q + 1, next)];
        assert(pads_insns(p0, n, j, next) == h + pads_insns(p0, n, j + 1, next));
        lemma_at_code_split(is, q, h, pads_insns(p0, n, j + 1, next));
        lemma_at(is, q, h, 0);
        lemma_at(is, q, h, 1);
        lemma_br(q + 1, next);
        lemma_pads_flags(is, p0, n, j + 1, next);
        assert(super::op::aflag_at(is, q));
        assert(super::op::aflag_at(is, q + 1));
    }
    assert forall|x: int| kpad(p0, j) <= x < p0 + 2 * n - 1 implies #[trigger] super::op::aflag_at(is, x) by {
        if j == 0 && x == p0 {
        } else if j > 0 && x < kpad(p0, j) + 2 {
            assert(x == kpad(p0, j) || x == kpad(p0, j) + 1);
        }
    }
}

/// The keys from `i` at `a` keep the flags rule, and a branch may land at
/// `a`.
proof fn lemma_keys_flags(
    is: Seq<Insn>,
    a: int,
    kes: Seq<Seq<u8>>,
    cls: Seq<Seq<Seq<u8>>>,
    i: int,
    back: int,
    fin: int,
    bail: int,
)
    requires
        0 <= a,
        0 <= i,
        forall|m: int| 0 <= m < kes.len() ==> 1 <= (#[trigger] kes[m]).len() <= 4,
        at_code(is, a, keys_insns(a, kes, cls, i, back, fin, bail)),
        a + keys_len(kes, cls, i) < 0x4_0000,
        0 <= back < 0x4_0000,
        0 <= fin < 0x4_0000,
        0 <= bail < 0x4_0000,
        super::emit::flags::lab(is, back),
        super::emit::flags::lab(is, fin),
        super::emit::flags::lab(is, bail),
    ensures
        super::op::aflags_in(is, a, a + keys_len(kes, cls, i)),
        super::emit::flags::lab(is, a),
    decreases kes.len() - i,
{
    lemma_keys_len(kes, cls, i);
    if i >= kes.len() || i >= cls.len() {
        lemma_at(is, a, seq![b_to(a, bail)], 0);
        lemma_br(a, bail);
        assert forall|x: int| a <= x < a + keys_len(kes, cls, i) implies #[trigger] super::op::aflag_at(is, x) by {
            assert(x == a);
        }
        return;
    }
    let kb = kes[i];
    let cs = cls[i];
    let n = kb.len() as int;
    let next = a + key_len(kb, cs);
    let t = a + 8 * n;
    let p0 = t + tri_len(cs, 0);
    let ck = kchk_insns(a, kb, 0, p0);
    let ad = seq![Insn::AddImm { d: 15, n: 15, imm: 1 }];
    let tr = tri_insns(t, cs, 0, back, fin);
    let pd = pads_insns(p0, n, 0, next);
    lemma_key_len(a, kb, cs, next, back, fin);
    lemma_keys_len(kes, cls, i + 1);
    lemma_kchk_len(a, kb, 0, p0);
    lemma_tri_len(t, cs, 0, back, fin);
    lemma_pads_len(p0, n, 0, next);
    lemma_at_code_split(is, a, key_insns(a, kb, cs, next, back, fin), keys_insns(next, kes, cls, i + 1, back, fin, bail));
    assert(key_insns(a, kb, cs, next, back, fin) == ck + ad + tr + pd);
    lemma_at_code_split(is, a, ck + ad + tr, pd);
    lemma_at_code_split(is, a, ck + ad, tr);
    lemma_at_code_split(is, a, ck, ad);
    lemma_keys_flags(is, next, kes, cls, i + 1, back, fin, bail);
    lemma_pads_flags(is, p0, n, 0, next);
    lemma_kchk_flags(is, a, kb, 0, p0);
    lemma_at(is, a + 8 * n - 1, ad, 0);
    assert(super::op::aflag_at(is, a + 8 * n - 1));
    lemma_tri_flags(is, t, cs, 0, back, fin);
    lemma_at(is, a, ck, 0);
    assert forall|x: int| a <= x < a + keys_len(kes, cls, i) implies #[trigger] super::op::aflag_at(is, x) by {
        if x < a + 8 * n - 1 {
        } else if x == a + 8 * n - 1 {
        } else if x < p0 {
        } else if x < next {
            assert(kpad(p0, 0) == p0);
        } else {
        }
    }
}

/// The flags rule over the words `x` of `t` at `a`, given the word before
/// `a` (for a first `b.cond`) and where its branches land.
proof fn lemma_part_flags(is: Seq<Insn>, a: int, t: Seq<Insn>, x: int)
    requires
        at_code(is, a, t),
        0 <= x < t.len(),
        t[x] is BCond ==> 1 <= x && (super::op::a64_sets(t[x - 1]) || t[x - 1] is BCond),
        (t[x] is B || super::check::is_cond(t[x])) ==> super::op::lands(is, super::check::target(a + x, t[x])),
    ensures
        super::op::aflag_at(is, a + x),
{
    lemma_at(is, a, t, x);
    if x > 0 {
        lemma_at(is, a, t, x - 1);
        assert(is[a + x - 1] == t[x - 1]);
    }
}

/// The loop's bounds (`btsim::refi_head_insns` with the bail class) keep
/// the flags rule.
#[verifier::spinoff_prover]
proof fn lemma_head_flags(is: Seq<Insn>, lp: int, l: BtLay, tk: bool)
    requires
        l.bail,
        0 <= lp,
        lp + 33 + tko(tk) < 0x4_0000,
        0 <= l.back < 0x4_0000,
        at_code(is, lp, refw_hd6(lp, l, tk)),
        super::emit::flags::lab(is, l.back),
        super::emit::flags::lab(is, lp + 32 + tko(tk)),
    ensures
        super::op::aflags_in(is, lp, lp + 6),
{
    let t = refw_hd6(lp, l, tk);
    lemma_br(lp + 1, lp + 32 + tko(tk));
    lemma_br(lp + 3, l.back);
    lemma_br(lp + 5, l.back);
    assert forall|x: int| 0 <= x < 6 implies #[trigger] super::op::aflag_at(is, lp + x) by {
        lemma_part_flags(is, lp, t, x);
    }
    assert forall|pc: int| lp <= pc < lp + 6 implies #[trigger] super::op::aflag_at(is, pc) by {
        assert(super::op::aflag_at(is, lp + (pc - lp)));
    }
}

/// The wide bail check keeps the flags rule.
#[verifier::spinoff_prover]
proof fn lemma_bail_flags(is: Seq<Insn>, lp: int, tk: bool)
    requires
        0 <= lp,
        lp + 33 + tko(tk) < 0x4_0000,
        at_code(is, lp + 6, refw_bail_insns(lp + 6, refw_kp(lp, tk), tk)),
        super::emit::flags::lab(is, refw_kp(lp, tk)),
        super::emit::flags::lab(is, lp + 21 + tko(tk)),
        super::emit::flags::lab(is, b3_pc()),
    ensures
        super::op::aflags_in(is, lp + 6, lp + 21 + tko(tk)),
{
    let a = lp + 6;
    let o = tko(tk);
    let kp = refw_kp(lp, tk);
    let t = refw_bail_insns(a, kp, tk);
    lemma_bail_split(is, a, kp, tk);
    let bh = bail_hd(a, kp);
    let bt = bail_tk(a, kp, tk);
    let tl = bail_tl(a + o);
    lemma_br(a + 2, kp);
    lemma_br(a + 4, kp);
    lemma_br(a + 6, kp);
    lemma_br(a + o + 5, a + o + 15);
    lemma_br(a + o + 8, b3_pc());
    lemma_br(a + o + 10, b3_pc());
    lemma_br(a + o + 12, b3_pc());
    lemma_br(a + o + 14, b3_pc());
    assert(t == bh + bt + tl);
    assert forall|x: int| 0 <= x < 15 + o implies #[trigger] super::op::aflag_at(is, a + x) by {
        if x < 3 {
            assert(t[x] == bh[x]);
        } else if x < 3 + o {
            assert(t[x] == bt[x - 3]);
        } else {
            assert(t[x] == tl[x - 3 - o]);
        }
        if x > 0 {
            if x - 1 < 3 {
                assert(t[x - 1] == bh[x - 1]);
            } else if x - 1 < 3 + o {
                assert(t[x - 1] == bt[x - 4]);
            } else {
                assert(t[x - 1] == tl[x - 4 - o]);
            }
        }
        lemma_part_flags(is, a, t, x);
    }
    assert forall|pc: int| a <= pc < a + 15 + o implies #[trigger] super::op::aflag_at(is, pc) by {
        assert(super::op::aflag_at(is, a + (pc - a)));
    }
}

/// The compare (`btsim::refi_cmp_insns`) and the jump over the wide block
/// keep the flags rule.
#[verifier::spinoff_prover]
proof fn lemma_cmp_flags(is: Seq<Insn>, lp: int, l: BtLay, end: int, tk: bool)
    requires
        l.bail,
        0 <= lp,
        lp + 33 + tko(tk) < end < 0x4_0000,
        0 <= l.back < 0x4_0000,
        at_code(is, lp + 21 + tko(tk), refi_cmp_insns(lp + 21 + tko(tk), lp, l)),
        at_code(is, lp + 32 + tko(tk), seq![b_to(lp + 32 + tko(tk), end)]),
        super::emit::flags::lab(is, l.back),
        super::emit::flags::lab(is, lp),
        super::emit::flags::lab(is, end),
    ensures
        super::op::aflags_in(is, lp + 21 + tko(tk), lp + 33 + tko(tk)),
{
    let o = tko(tk);
    let a = lp + 21 + o;
    let t = refi_cmp_insns(a, lp, l);
    lemma_br(a + 7, l.back);
    lemma_br(a + 10, lp);
    lemma_br(lp + 32 + o, end);
    assert forall|x: int| 0 <= x < 11 implies #[trigger] super::op::aflag_at(is, a + x) by {
        lemma_part_flags(is, a, t, x);
    }
    lemma_part_flags(is, lp + 32 + o, seq![b_to(lp + 32 + o, end)], 0);
    assert forall|pc: int| a <= pc < lp + 33 + o implies #[trigger] super::op::aflag_at(is, pc) by {
        if pc < a + 11 {
            assert(super::op::aflag_at(is, a + (pc - a)));
        } else {
            assert(super::op::aflag_at(is, lp + 32 + o + 0));
        }
    }
}

/// The wide loop at `lp` keeps the flags rule, its branches to the
/// backtrack routine, the bail exit, its own words and its end.
pub(crate) proof fn lemma_refw_flags(
    is: Seq<Insn>,
    lp: int,
    l: BtLay,
    tk: bool,
    kes: Seq<Seq<u8>>,
    cls: Seq<Seq<Seq<u8>>>,
)
    requires
        l.bail,
        0 <= lp,
        forall|m: int| 0 <= m < kes.len() ==> 1 <= (#[trigger] kes[m]).len() <= 4,
        at_code(is, lp, refw_loop_insns(lp, l, tk, kes, cls)),
        refw_end(lp, tk, kes, cls) < 0x4_0000,
        0 <= l.back < 0x4_0000,
        super::emit::flags::lab(is, l.back),
        super::emit::flags::lab(is, b3_pc()),
        super::emit::flags::lab(is, refw_end(lp, tk, kes, cls)),
    ensures
        super::op::aflags_in(is, lp, refw_end(lp, tk, kes, cls)),
{
    let o = tko(tk);
    let kp = refw_kp(lp, tk);
    let end = refw_end(lp, tk, kes, cls);
    let kz = keys_insns(kp, kes, cls, 0, l.back, lp, b3_pc());
    lemma_keys_len(kes, cls, 0);
    lemma_keys_ilen(kp, kes, cls, 0, l.back, lp, b3_pc());
    lemma_loop_split(is, lp, l, tk, kes, cls);
    let hd_ = refw_hd6(lp, l, tk);
    let cm = refi_cmp_insns(lp + 21 + o, lp, l);
    let jb = seq![b_to(lp + 32 + o, end)];
    assert(super::emit::flags::lab(is, lp)) by {
        lemma_at(is, lp, hd_, 0);
    }
    assert(super::emit::flags::lab(is, lp + 21 + o)) by {
        lemma_at(is, lp + 21 + o, cm, 0);
    }
    assert(super::emit::flags::lab(is, lp + 32 + o)) by {
        lemma_at(is, lp + 32 + o, jb, 0);
    }
    lemma_keys_flags(is, kp, kes, cls, 0, l.back, lp, b3_pc());
    lemma_head_flags(is, lp, l, tk);
    lemma_bail_flags(is, lp, tk);
    lemma_cmp_flags(is, lp, l, end, tk);
    super::emit::flags::lemma_in_cat(is, lp, lp + 6, lp + 21 + o);
    super::emit::flags::lemma_in_cat(is, lp, lp + 21 + o, kp);
    super::emit::flags::lemma_in_cat(is, lp, kp, end);
}

// ---- The table and the compare as values ----

/// The compare's table: each key, its encoding, and its class's
/// encodings, in [`kclass`]'s order, under Turkish casing or not (`tk`,
/// BT-ref-tk). The template's builder reads it.
pub(crate) struct WTable {
    pub(crate) keys: Vec<u32>,
    pub(crate) kenc: Vec<Vec<u8>>,
    pub(crate) cenc: Vec<Vec<Vec<u8>>>,
    pub(crate) tk: bool,
}

/// `w` holds keys, their encodings and their classes' encodings.
pub(crate) open spec fn wtable_ok(w: WTable) -> bool {
    let n = w.keys@.len();
    &&& w.kenc@.len() == n
    &&& w.cenc@.len() == n
    &&& forall|i: int| 0 <= i < n ==> ckey(#[trigger] w.keys@[i], w.tk)
    &&& forall|i: int| 0 <= i < n ==> (#[trigger] w.kenc@[i])@ == encode_scalar(w.keys@[i])
    &&& forall|i: int| 0 <= i < n ==> (#[trigger] w.cenc@[i])@.len() == kclass(w.keys@[i], w.tk).len()
    &&& forall|i: int, j: int|
        0 <= i < n && 0 <= j < kclass(w.keys@[i], w.tk).len() ==> (#[trigger] w.cenc@[i]@[j])@ == encode_scalar(
            kclass(w.keys@[i], w.tk)[j],
        )
}

/// [`kclass`] as a value.
pub(crate) fn kclass_x(d: u32, tk: bool) -> (r: Vec<u32>)
    ensures
        r@ == kclass(d, tk),
{
    if tk && (d == 0x49 || d == 0x69 || d == 0x130 || d == 0x131) {
        let mut r: Vec<u32> = Vec::new();
        r.push(d);
        r.push(
            if d == 0x49 {
                0x131
            } else if d == 0x69 {
                0x130
            } else if d == 0x130 {
                0x69
            } else {
                0x49
            },
        );
        assert(r@ =~= kclass(d, tk));
        r
    } else {
        wclass_x(d)
    }
}

/// The table of the keys `keys` under Turkish casing `tk`.
pub(crate) fn wtable_x(keys: Vec<u32>, tk: bool) -> (r: WTable)
    requires
        forall|i: int| 0 <= i < keys@.len() ==> ckey(#[trigger] keys@[i], tk),
    ensures
        wtable_ok(r),
        r.keys@ == keys@,
        r.tk == tk,
{
    let mut kenc: Vec<Vec<u8>> = Vec::new();
    let mut cenc: Vec<Vec<Vec<u8>>> = Vec::new();
    let mut i: usize = 0;
    while i < keys.len()
        invariant
            i <= keys@.len(),
            forall|k: int| 0 <= k < keys@.len() ==> ckey(#[trigger] keys@[k], tk),
            kenc@.len() == i,
            cenc@.len() == i,
            forall|k: int| 0 <= k < i ==> (#[trigger] kenc@[k])@ == encode_scalar(keys@[k]),
            forall|k: int| 0 <= k < i ==> (#[trigger] cenc@[k])@.len() == kclass(keys@[k], tk).len(),
            forall|k: int, j: int|
                0 <= k < i && 0 <= j < kclass(keys@[k], tk).len() ==> (#[trigger] cenc@[k]@[j])@ == encode_scalar(
                    kclass(keys@[k], tk)[j],
                ),
        decreases keys@.len() - i,
    {
        let d = keys[i];
        assert(ckey(keys@[i as int], tk));
        proof {
            lemma_ckey(d, tk);
        }
        kenc.push(super::btwide::enc_x(d));
        let ms = kclass_x(d, tk);
        let mut ce: Vec<Vec<u8>> = Vec::new();
        let mut j: usize = 0;
        while j < ms.len()
            invariant
                j <= ms@.len(),
                ms@ == kclass(d, tk),
                forall|m: int| 0 <= m < kclass(d, tk).len() ==> is_scalar(#[trigger] kclass(d, tk)[m]),
                ce@.len() == j,
                forall|jj: int| 0 <= jj < j ==> (#[trigger] ce@[jj])@ == encode_scalar(ms@[jj]),
            decreases ms@.len() - j,
        {
            assert(is_scalar(kclass(d, tk)[j as int]));
            ce.push(super::btwide::enc_x(ms[j]));
            j += 1;
        }
        cenc.push(ce);
        i += 1;
    }
    WTable { keys, kenc, cenc, tk }
}

/// `lit` is at `pos` of `s` ([`literal_spec`]).
fn lit_at_x(s: &[u8], pos: usize, lit: &Vec<u8>) -> (r: bool)
    ensures
        r == literal_spec(s@, pos as int, lit@),
{
    proof {
        reveal(literal_spec);
    }
    let sl = s.len();
    if pos > sl || lit.len() > sl - pos {
        return false;
    }
    let mut j: usize = 0;
    while j < lit.len()
        invariant
            j <= lit@.len(),
            pos + lit@.len() <= s@.len(),
            sl == s@.len(),
            forall|jj: int| 0 <= jj < j ==> s@[pos + jj] == lit@[jj],
        decreases lit@.len() - j,
    {
        if s[pos + j] != lit[j] {
            proof {
                reveal(literal_spec);
                let sub = s@.subrange(pos as int, pos + lit@.len());
                assert(sub[j as int] == s@[pos + j]);
                assert(sub != lit@);
            }
            return false;
        }
        j += 1;
    }
    proof {
        reveal(literal_spec);
        assert(s@.subrange(pos as int, pos + lit@.len()) =~= lit@);
    }
    true
}

/// [`key_at`] as a value.
fn key_at_x(w: &WTable, whole: &[u8], b: usize, e: usize) -> (r: Option<usize>)
    requires
        wtable_ok(*w),
    ensures
        r matches Some(i) ==> key_at(w.keys@, whole@, b as int, e as int, 0) == Some(i as int),
        r is None ==> key_at(w.keys@, whole@, b as int, e as int, 0) is None,
{
    let mut i: usize = 0;
    while i < w.keys.len()
        invariant
            wtable_ok(*w),
            i <= w.keys@.len(),
            key_at(w.keys@, whole@, b as int, e as int, 0) == key_at(w.keys@, whole@, b as int, e as int, i as int),
        decreases w.keys@.len() - i,
    {
        let k = &w.kenc[i];
        assert(k@ == encode_scalar(w.keys@[i as int]));
        if k.len() <= e && b <= e - k.len() && lit_at_x(whole, b, k) {
            return Some(i);
        }
        i += 1;
    }
    None
}

/// [`mem_at`] over the class of the key `i` as a value.
fn mem_at_x(w: &WTable, i: usize, s: &[u8], pos: usize) -> (r: Option<usize>)
    requires
        wtable_ok(*w),
        i < w.keys@.len(),
    ensures
        r matches Some(x) ==> mem_at(kclass(w.keys@[i as int], w.tk), s@, pos as int, 0) == Some(x as int),
        r is None ==> mem_at(kclass(w.keys@[i as int], w.tk), s@, pos as int, 0) is None,
{
    let _sl = s.len();
    let ghost ms = kclass(w.keys@[i as int], w.tk);
    let c = &w.cenc[i];
    assert(c@.len() == ms.len());
    let mut j: usize = 0;
    while j < c.len()
        invariant
            wtable_ok(*w),
            i < w.keys@.len(),
            ms == kclass(w.keys@[i as int], w.tk),
            _sl == s@.len(),
            c@ == w.cenc@[i as int]@,
            c@.len() == ms.len(),
            j <= ms.len(),
            mem_at(ms, s@, pos as int, 0) == mem_at(ms, s@, pos as int, j as int),
        decreases ms.len() - j,
    {
        let m = &c[j];
        assert(m@ == encode_scalar(ms[j as int]));
        if lit_at_x(s, pos, m) {
            proof {
                reveal(literal_spec);
                assert(pos + m@.len() <= s@.len());
            }
            return Some(pos + m.len());
        }
        j += 1;
    }
    None
}

/// An answer of the compare as the spec's.
pub(crate) open spec fn lift(r: Option<Option<usize>>) -> Option<Option<int>> {
    match r {
        None => None,
        Some(None) => Some(None),
        Some(Some(x)) => Some(Some(x as int)),
    }
}

/// [`refw_walk`] as a value, with the tables' lower-case map `lcc` (`t`'s
/// at `LCC_OFFSET`): what the template answers.
#[allow(dead_code, clippy::too_many_arguments)] // the tests' oracle; TODO(#1825): the template's
pub(crate) fn refw_walk_x(
    lcc: &[u8],
    w: &WTable,
    s: &[u8],
    whole: &[u8],
    pos: usize,
    b: usize,
    e: usize,
    Ghost(t): Ghost<Seq<u8>>,
) -> (r: Option<Option<usize>>)
    requires
        wtable_ok(*w),
        lcc@.len() == 256,
        forall|i: int| 0 <= i < 256 ==> #[trigger] lcc@[i] == t[crate::tables::LCC_OFFSET + i],
        e <= whole@.len(),
        pos <= s@.len(),
    ensures
        lift(r) == refw_walk(t, w.tk, w.keys@, s@, whole@, pos as int, b as int, e as int),
{
    let sl = s.len();
    let mut cp = pos;
    let mut cb = b;
    loop
        invariant
            wtable_ok(*w),
            lcc@.len() == 256,
            forall|i: int| 0 <= i < 256 ==> #[trigger] lcc@[i] == t[crate::tables::LCC_OFFSET + i],
            e <= whole@.len(),
            cp <= s@.len(),
            sl == s@.len(),
            refw_walk(t, w.tk, w.keys@, s@, whole@, pos as int, b as int, e as int) == refw_walk(
                t,
                w.tk,
                w.keys@,
                s@,
                whole@,
                cp as int,
                cb as int,
                e as int,
            ),
        decreases e - cb,
    {
        proof {
            reveal_with_fuel(refw_walk, 2);
        }
        if cb >= e {
            return Some(Some(cp));
        }
        if cp >= sl {
            return Some(None);
        }
        let gb = whole[cb];
        let u = s[cp];
        if gb < 0x80 && !(w.tk && (gb == 0x49 || gb == 0x69)) {
            if u >= 0x80 {
                if gb == 0x4b || gb == 0x6b || gb == 0x53 || gb == 0x73 {
                    return None;
                }
                return Some(None);
            }
            if lcc[u as usize] != lcc[gb as usize] {
                return Some(None);
            }
            cp += 1;
            cb += 1;
        } else {
            match key_at_x(w, whole, cb, e) {
                None => {
                    return None;
                },
                Some(i) => {
                    proof {
                        lemma_key_at(w.keys@, whole@, cb as int, e as int, 0);
                        lemma_ckey(w.keys@[i as int], w.tk);
                    }
                    let n = w.kenc[i].len();
                    match mem_at_x(w, i, s, cp) {
                        None => {
                            return Some(None);
                        },
                        Some(p2) => {
                            proof {
                                let j = lemma_mem_found(kclass(w.keys@[i as int], w.tk), s@, cp as int, 0);
                                reveal(literal_spec);
                            }
                            cp = p2;
                            cb += n;
                        },
                    }
                },
            }
        }
    }
}


// ---- The builder ----

/// The units of each run of `v`.
pub(crate) open spec fn vv(v: Seq<Vec<u8>>) -> Seq<Seq<u8>> {
    Seq::new(v.len(), |i: int| v[i]@)
}

/// A copy of the run `v`.
fn copy_units(v: &Vec<u8>) -> (r: Vec<u8>)
    ensures
        r@ == v@,
{
    let mut r: Vec<u8> = Vec::new();
    let mut i: usize = 0;
    while i < v.len()
        invariant
            i <= v@.len(),
            r@ == v@.subrange(0, i as int),
        decreases v@.len() - i,
    {
        r.push(v[i]);
        i += 1;
        proof {
            assert(r@ =~= v@.subrange(0, i as int));
        }
    }
    assert(v@.subrange(0, v@.len() as int) =~= v@);
    r
}

/// [`pick`] as a value.
fn pick_x(cs: &Vec<Vec<u8>>, j: usize, u: u8) -> (r: Vec<Vec<u8>>)
    ensures
        vv(r@) == pick(vv(cs@), j as int, u),
        r@.len() <= cs@.len(),
{
    let mut r: Vec<Vec<u8>> = Vec::new();
    let mut i: usize = 0;
    while i < cs.len()
        invariant
            i <= cs@.len(),
            vv(r@) == pick(vv(cs@).subrange(0, i as int), j as int, u),
            r@.len() <= i,
        decreases cs@.len() - i,
    {
        let ghost s = vv(cs@).subrange(0, i as int + 1);
        assert(s.drop_last() =~= vv(cs@).subrange(0, i as int));
        assert(s.last() == cs@[i as int]@);
        let e = &cs[i];
        if j < e.len() && e[j] == u {
            let ghost r0 = r@;
            r.push(copy_units(e));
            proof {
                assert(vv(r@) =~= vv(r0).push(cs@[i as int]@));
            }
        } else {
            proof {
                assert(!(0 <= j < s.last().len() && s.last()[j as int] == u));
            }
        }
        i += 1;
        proof {
            assert(vv(r@) == pick(s, j as int, u));
        }
    }
    assert(vv(cs@).subrange(0, cs@.len() as int) =~= vv(cs@));
    r
}

/// The words' cap of a key's trie.
pub(crate) const REFW_CAP: usize = 0x1_0000;

/// [`tri_len`], computed, where it is at most [`REFW_CAP`].
fn tri_len_x(cs: &Vec<Vec<u8>>, j: usize) -> (r: Option<usize>)
    requires
        j <= 5,
        tw(vv(cs@), j as int),
    ensures
        r matches Some(x) ==> x == tri_len(vv(cs@), j as int) && x <= REFW_CAP,
        r is None ==> tri_len(vv(cs@), j as int) > REFW_CAP,
    decreases 5 - j, 1int,
{
    if cs.len() == 0 || j > 4 || cs[0].len() <= j {
        proof {
            if cs@.len() > 0 {
                assert(vv(cs@)[0] == cs@[0]@);
            }
        }
        return Some(1);
    }
    proof {
        assert(vv(cs@)[0] == cs@[0]@);
        lemma_tw_long(vv(cs@), j as int);
        assert forall|m: int| 0 <= m < cs@.len() implies j < (#[trigger] cs@[m])@.len() by {
            assert(vv(cs@)[m] == cs@[m]@);
        }
        lemma_kids_len(0, vv(cs@), j as int, 0, 0, 0);
    }
    if cs.len() > 0x8000 {
        return None;
    }
    match kids_len_x(cs, j) {
        Some(kl) => {
            let x = 5 + 2 * cs.len() + kl;
            if x > REFW_CAP {
                None
            } else {
                Some(x)
            }
        },
        None => None,
    }
}

/// [`kids_len`] from the first child, computed, where it is at most
/// [`REFW_CAP`]: a loop from the last child back.
fn kids_len_x(cs: &Vec<Vec<u8>>, j: usize) -> (r: Option<usize>)
    requires
        j <= 4,
        tw(vv(cs@), j as int),
        forall|m: int| 0 <= m < cs@.len() ==> j < (#[trigger] cs@[m])@.len(),
    ensures
        r matches Some(x) ==> x == kids_len(vv(cs@), j as int, 0) && x <= REFW_CAP,
        r is None ==> kids_len(vv(cs@), j as int, 0) > REFW_CAP,
    decreases 5 - j, 0int,
{
    let ghost c = vv(cs@);
    let mut i: usize = cs.len();
    let mut acc: usize = 0;
    assert(kids_len(c, j as int, i as int) == 0);
    while i > 0
        invariant
            c == vv(cs@),
            j <= 4,
            tw(c, j as int),
            forall|m: int| 0 <= m < cs@.len() ==> j < (#[trigger] cs@[m])@.len(),
            i <= cs@.len(),
            acc == kids_len(c, j as int, i as int),
            acc <= REFW_CAP,
        decreases i,
    {
        i -= 1;
        assert(c[i as int] == cs@[i as int]@);
        let u = cs[i][j];
        let f = pick_x(cs, j, u);
        proof {
            lemma_pick_tw(c, j as int, u);
            lemma_kids_len(0, c, j as int, i as int + 1, 0, 0);
            assert(kids_len(c, j as int, i as int) == tri_len(pick(c, j as int, u), j + 1) + kids_len(c, j as int, i + 1));
            lemma_kids_mono(c, j as int, 0, i as int);
        }
        match tri_len_x(&f, j + 1) {
            Some(a) => {
                if a > REFW_CAP - acc {
                    return None;
                }
                acc += a;
            },
            None => {
                proof {
                    lemma_kids_len(0, c, j as int, i as int + 1, 0, 0);
                }
                return None;
            },
        }
    }
    Some(acc)
}

/// Appends the trie at `a` over `cs` at depth `j` to `out`
/// ([`tri_insns`]).
#[verifier::spinoff_prover]
fn tri_b(out: &mut Ops, a: usize, cs: &Vec<Vec<u8>>, j: usize, back: usize, fin: usize)
    requires
        j <= 5,
        tw(vv(cs@), j as int),
        tri_len(vv(cs@), j as int) <= REFW_CAP,
        a + (6 - j) * REFW_CAP < 0x4000_0000,
        back < 0x4000_0000,
        fin < 0x4000_0000,
        old(out).low(),
    ensures
        final(out).low(),
        final(out)@ == old(out)@ + tri_insns(a as int, vv(cs@), j as int, back as int, fin as int),
    decreases 5 - j,
{
    let ghost c = vv(cs@);
    let ghost start = old(out)@;
    if cs.len() == 0 || j > 4 || cs[0].len() <= j {
        proof {
            if cs@.len() > 0 {
                assert(c[0] == cs@[0]@);
            }
        }
        if cs.len() == 0 || j > 4 {
            out.push(b_to_x(a, back));
        } else {
            out.push(b_to_x(a, fin));
        }
        assert(out@ =~= start + tri_insns(a as int, c, j as int, back as int, fin as int));
        return;
    }
    proof {
        assert(c[0] == cs@[0]@);
        lemma_tw_long(c, j as int);
        lemma_kids_len(0, c, j as int, 0, 0, 0);
    }
    let n = cs.len();
    let d = a + 4;
    let k = d + 2 * n + 1;
    let ghost ds = dsp_insns(d as int, c, j as int, 0, k as int);
    let ghost tl = seq![b_to(d + 2 * n, back as int)];
    let ghost ks = kids_insns(k as int, c, j as int, 0, back as int, fin as int);
    let ghost h = seq![Insn::CmpX2X1, bc(a + 1, Cond::Hs, back as int), Insn::LdrbSubject { t: 9, m: 2 }, Insn::AddX2];
    assert(tri_insns(a as int, c, j as int, back as int, fin as int) == h + ds + tl + ks);
    out.push(Op::CmpPosLen);
    out.push(bc_x(a + 1, Cond::Hs, back));
    out.push(Op::LoadUnit { t: 9, m: 2 });
    out.push(Op::IncPos);
    assert(out@ =~= start + h);
    // The dispatch.
    let mut i: usize = 0;
    let mut acc: usize = 0;
    while i < n
        invariant
            n == cs@.len(),
            c == vv(cs@),
            0 <= j <= 4,
            tw(c, j as int),
            forall|m: int| 0 <= m < n ==> j < (#[trigger] c[m]).len(),
            tri_len(c, j as int) <= REFW_CAP,
            tri_len(c, j as int) == 5 + 2 * n + kids_len(c, j as int, 0),
            a + (6 - j) * REFW_CAP < 0x4000_0000,
            back < 0x4000_0000,
            d == a + 4,
            k == d + 2 * n + 1,
            i <= n,
            acc == kids_len(c, j as int, 0) - kids_len(c, j as int, i as int),
            0 <= kids_len(c, j as int, i as int),
            out.low(),
            start + h + ds == out@ + dsp_insns(d + 2 * i, c, j as int, i as int, k as int),
        decreases n - i,
    {
        let ghost pre = out@;
        assert(c[i as int] == cs@[i as int]@);
        let u = cs[i][j];
        let at = d + 2 * i;
        proof {
            lemma_kids_len(0, c, j as int, i as int + 1, 0, 0);
            lemma_tri_len(0, pick(c, j as int, u), j + 1, 0, 0);
            assert(kids_len(c, j as int, i as int) == tri_len(pick(c, j as int, u), j + 1) + kids_len(c, j as int, i + 1));
        }
        out.push(Op::CmpWImm { n: 9, imm: u as u32 });
        out.push(bc_x(at + 1, Cond::Eq, k + acc));
        let f = pick_x(cs, j, u);
        proof {
            lemma_pick_tw(c, j as int, u);
        }
        let fl = match tri_len_x(&f, j + 1) {
            Some(x) => x,
            None => {
                proof {
                    assert(false);
                }
                0
            },
        };
        proof {
            let hh = seq![Insn::CmpImm { n: 9, imm: c[i as int][j as int] as u32 }, bc(at + 1, Cond::Eq, kaddr(k as int, c, j as int, i as int))];
            assert(out@ =~= pre + hh);
            assert(dsp_insns(at as int, c, j as int, i as int, k as int) == hh + dsp_insns(at + 2, c, j as int, i + 1, k as int));
        }
        acc += fl;
        i += 1;
    }
    assert(dsp_insns(d + 2 * n, c, j as int, n as int, k as int) =~= Seq::<Insn>::empty());
    out.push(b_to_x(d + 2 * n, back));
    assert(out@ =~= start + h + ds + tl);
    // The children.
    let mut i: usize = 0;
    let mut acc: usize = 0;
    while i < n
        invariant
            n == cs@.len(),
            c == vv(cs@),
            0 <= j <= 4,
            tw(c, j as int),
            forall|m: int| 0 <= m < n ==> j < (#[trigger] c[m]).len(),
            tri_len(c, j as int) <= REFW_CAP,
            tri_len(c, j as int) == 5 + 2 * n + kids_len(c, j as int, 0),
            a + (6 - j) * REFW_CAP < 0x4000_0000,
            back < 0x4000_0000,
            fin < 0x4000_0000,
            d == a + 4,
            k == d + 2 * n + 1,
            i <= n,
            acc == kids_len(c, j as int, 0) - kids_len(c, j as int, i as int),
            0 <= kids_len(c, j as int, i as int),
            out.low(),
            start + h + ds + tl + ks == out@ + kids_insns(k + acc, c, j as int, i as int, back as int, fin as int),
        decreases n - i,
    {
        let ghost pre = out@;
        assert(c[i as int] == cs@[i as int]@);
        let u = cs[i][j];
        let f = pick_x(cs, j, u);
        proof {
            lemma_pick_tw(c, j as int, u);
            lemma_kids_len(0, c, j as int, i as int + 1, 0, 0);
            lemma_tri_len(0, pick(c, j as int, u), j + 1, 0, 0);
            assert(kids_len(c, j as int, i as int) == tri_len(pick(c, j as int, u), j + 1) + kids_len(c, j as int, i + 1));
        }
        let fl = match tri_len_x(&f, j + 1) {
            Some(x) => x,
            None => {
                proof {
                    assert(false);
                }
                0
            },
        };
        tri_b(out, k + acc, &f, j + 1, back, fin);
        proof {
            assert(kids_insns((k + acc) as int, c, j as int, i as int, back as int, fin as int) == tri_insns(
                (k + acc) as int,
                vv(f@),
                j + 1,
                back as int,
                fin as int,
            ) + kids_insns((k + acc + fl) as int, c, j as int, i + 1, back as int, fin as int));
            assert(pre + kids_insns((k + acc) as int, c, j as int, i as int, back as int, fin as int) =~= out@ + kids_insns(
                (k + acc + fl) as int,
                c,
                j as int,
                i + 1,
                back as int,
                fin as int,
            ));
        }
        acc += fl;
        i += 1;
    }
    assert(kids_insns((k + acc) as int, c, j as int, n as int, back as int, fin as int) =~= Seq::<Insn>::empty());
    assert(out@ =~= start + tri_insns(a as int, c, j as int, back as int, fin as int));
}

/// The units of each run of each list of `v`.
pub(crate) open spec fn vvv(v: Seq<Vec<Vec<u8>>>) -> Seq<Seq<Seq<u8>>> {
    Seq::new(v.len(), |i: int| vv(v[i]@))
}

/// Appends a key's compares from unit 0 at `a` to `out` ([`kchk_insns`]).
fn kchk_b(out: &mut Ops, a: usize, kb: &Vec<u8>, p0: usize)
    requires
        1 <= kb@.len() <= 4,
        a + 32 < 0x4000_0000,
        p0 + 8 < 0x4000_0000,
        old(out).low(),
    ensures
        final(out).low(),
        final(out)@ == old(out)@ + kchk_insns(a as int, kb@, 0, p0 as int),
{
    let ghost start = old(out)@;
    let n = kb.len();
    let mut j: usize = 0;
    let mut at: usize = a;
    while j < n
        invariant
            n == kb@.len() <= 4,
            j <= n,
            a + 32 < 0x4000_0000,
            p0 + 8 < 0x4000_0000,
            at == if j == 0 {
                a as int
            } else {
                a + 8 * j - 1
            },
            out.low(),
            start + kchk_insns(a as int, kb@, 0, p0 as int) == out@ + kchk_insns(at as int, kb@, j as int, p0 as int),
        decreases n - j,
    {
        let ghost pre = out@;
        let pd = if j == 0 {
            p0
        } else {
            p0 + 2 * j - 1
        };
        let b = if j == 0 {
            at
        } else {
            out.push(Op::AddImm { d: 15, n: 15, imm: 1 });
            at + 1
        };
        out.push(Op::CmpReg { n: 15, m: 14 });
        out.push(bc_x(b + 1, Cond::Hs, pd));
        out.push(Op::CmpReg { n: 15, m: 1 });
        out.push(bc_x(b + 3, Cond::Hs, pd));
        out.push(Op::LoadUnit { t: 9, m: 15 });
        out.push(Op::CmpWImm { n: 9, imm: kb[j] as u32 });
        out.push(bc_x(b + 6, Cond::Ne, pd));
        proof {
            let h: Seq<Insn> = if j == 0 {
                seq![]
            } else {
                seq![Insn::AddImm { d: 15, n: 15, imm: 1 }]
            };
            let body = seq![
                Insn::CmpReg { n: 15, m: 14 },
                bc(b + 1, Cond::Hs, pd as int),
                Insn::CmpReg { n: 15, m: 1 },
                bc(b + 3, Cond::Hs, pd as int),
                Insn::LdrbSubject { t: 9, m: 15 },
                Insn::CmpImm { n: 9, imm: kb@[j as int] as u32 },
                bc(b + 6, Cond::Ne, pd as int),
            ];
            assert(pd as int == kpad(p0 as int, j as int));
            assert(out@ =~= pre + h + body);
            assert(kchk_insns(at as int, kb@, j as int, p0 as int) == h + body + kchk_insns(b + 7, kb@, j + 1, p0 as int));
            assert(pre + kchk_insns(at as int, kb@, j as int, p0 as int) =~= out@ + kchk_insns(
                b + 7,
                kb@,
                j + 1,
                p0 as int,
            ));
        }
        at = b + 7;
        j += 1;
    }
    assert(kchk_insns(at as int, kb@, n as int, p0 as int) =~= Seq::<Insn>::empty());
    assert(out@ =~= start + kchk_insns(a as int, kb@, 0, p0 as int));
}

/// Appends a key's pads at `p0` to `out` ([`pads_insns`]).
fn pads_b(out: &mut Ops, p0: usize, n: usize, next: usize)
    requires
        1 <= n <= 4,
        p0 + 8 < 0x4000_0000,
        next < 0x4000_0000,
        old(out).low(),
    ensures
        final(out).low(),
        final(out)@ == old(out)@ + pads_insns(p0 as int, n as int, 0, next as int),
{
    let ghost start = old(out)@;
    out.push(b_to_x(p0, next));
    proof {
        assert(pads_insns(p0 as int, n as int, 0, next as int) == seq![b_to(p0 as int, next as int)] + pads_insns(
            p0 as int,
            n as int,
            1,
            next as int,
        ));
    }
    let mut j: usize = 1;
    while j < n
        invariant
            1 <= j <= n <= 4,
            p0 + 8 < 0x4000_0000,
            next < 0x4000_0000,
            out.low(),
            start + pads_insns(p0 as int, n as int, 0, next as int) == out@ + pads_insns(p0 as int, n as int, j as int, next as int),
        decreases n - j,
    {
        let ghost pre = out@;
        let q = p0 + 2 * j - 1;
        out.push(Op::SubImm { d: 15, n: 15, imm: j as u32 });
        out.push(b_to_x(q + 1, next));
        proof {
            let h = seq![Insn::SubImm { d: 15, n: 15, imm: j as u32 }, b_to(q + 1, next as int)];
            assert(q as int == kpad(p0 as int, j as int));
            assert(out@ =~= pre + h);
            assert(pads_insns(p0 as int, n as int, j as int, next as int) == h + pads_insns(p0 as int, n as int, j + 1, next as int));
        }
        j += 1;
    }
    assert(pads_insns(p0 as int, n as int, n as int, next as int) =~= Seq::<Insn>::empty());
}

/// [`keys_len`] of the table's keys, computed, where every key's trie is
/// at most [`REFW_CAP`] words and they fit in `max`.
pub(crate) fn keys_len_x(w: &WTable, max: usize) -> (r: Option<usize>)
    requires
        wtable_ok(*w),
        max <= 0x100_0000,
    ensures
        r matches Some(x) ==> x == keys_len(vv(w.kenc@), vvv(w.cenc@), 0) && x <= max && forall|i: int|
            0 <= i < w.keys@.len() ==> tri_len(#[trigger] vvv(w.cenc@)[i], 0) <= REFW_CAP,
        r is None ==> !(forall|i: int| 0 <= i < w.keys@.len() ==> tri_len(#[trigger] vvv(w.cenc@)[i], 0) <= REFW_CAP)
            || keys_len(vv(w.kenc@), vvv(w.cenc@), 0) > max,
{
    let n = w.keys.len();
    let ghost kes = vv(w.kenc@);
    let ghost cls = vvv(w.cenc@);
    let mut i: usize = n;
    let mut tot: usize = 1;
    proof {
        assert(keys_len(kes, cls, n as int) == 1);
    }
    while i > 0
        invariant
            wtable_ok(*w),
            n == w.keys@.len(),
            kes == vv(w.kenc@),
            cls == vvv(w.cenc@),
            i <= n,
            tot == keys_len(kes, cls, i as int),
            tot <= max + 1,
            max <= 0x100_0000,
            forall|m: int| i <= m < n ==> tri_len(#[trigger] cls[m], 0) <= REFW_CAP,
        decreases i,
    {
        i -= 1;
        proof {
            lemma_wtable_cls(w, i as int);
        }
        let kl = w.kenc[i].len();
        let tl = match tri_len_x(&w.cenc[i], 0) {
            Some(x) => x,
            None => {
                proof {
                    assert(vvv(w.cenc@)[i as int] == vv(w.cenc@[i as int]@));
                }
                return None;
            },
        };
        let x = 8 * kl + tl + 2 * kl - 1;
        if x > max || tot > max + 1 - x {
            proof {
                assert(kes[i as int] == w.kenc@[i as int]@);
                assert(cls[i as int] == vv(w.cenc@[i as int]@));
                lemma_keys_ge(kes, cls, i as int);
            }
            return None;
        }
        proof {
            assert(kes[i as int] == w.kenc@[i as int]@);
            assert(cls[i as int] == vv(w.cenc@[i as int]@));
        }
        tot += x;
    }
    if tot > max {
        return None;
    }
    Some(tot)
}

/// A trie has a word at least.
proof fn lemma_tri_pos(cs: Seq<Seq<u8>>, j: int)
    ensures
        tri_len(cs, j) >= 1,
    decreases 5 - j, 1int, 0int,
{
    if !(cs.len() == 0 || j < 0 || j > 4 || cs[0].len() <= j) {
        lemma_kids_pos(cs, j, 0);
    }
}

/// The children's words are not negative.
proof fn lemma_kids_pos(cs: Seq<Seq<u8>>, j: int, i: int)
    ensures
        kids_len(cs, j, i) >= 0,
    decreases 5 - j, 0int, cs.len() - i,
{
    if !(i < 0 || i >= cs.len() || j < 0 || j > 4) {
        lemma_tri_pos(pick(cs, j, cs[i][j]), j + 1);
        lemma_kids_pos(cs, j, i + 1);
    }
}

/// The keys from the first have at least the words of the keys from `i`.
proof fn lemma_keys_ge(kes: Seq<Seq<u8>>, cls: Seq<Seq<Seq<u8>>>, i: int)
    requires
        0 <= i,
    ensures
        keys_len(kes, cls, 0) >= keys_len(kes, cls, i),
    decreases i,
{
    if i > 0 {
        lemma_keys_ge(kes, cls, i - 1);
        if i - 1 < kes.len() && i - 1 < cls.len() {
            lemma_tri_pos(cls[i - 1], 0);
        }
    }
}

/// A table's class encodings are a trie's candidates: one to four units
/// each, at or above 0x80, none a proper prefix of another.
proof fn lemma_wtable_cls(w: &WTable, i: int)
    requires
        wtable_ok(*w),
        0 <= i < w.keys@.len(),
    ensures
        vv(w.cenc@[i]@) == encs(kclass(w.keys@[i], w.tk)),
        tw(vv(w.cenc@[i]@), 0),
        1 <= w.kenc@[i]@.len() <= 4,
        w.kenc@[i]@ == encode_scalar(w.keys@[i]),
{
    let d = w.keys@[i];
    assert(ckey(d, w.tk));
    lemma_ckey(d, w.tk);
    let ms = kclass(d, w.tk);
    assert(vv(w.cenc@[i]@) =~= encs(ms)) by {
        assert forall|q: int| 0 <= q < ms.len() implies vv(w.cenc@[i]@)[q] == encs(ms)[q] by {
            assert(w.cenc@[i]@[q]@ == encode_scalar(ms[q]));
        }
    }
    lemma_tri_mem(ms, seq![], 0);
}

/// Appends the key `kb` with its class's encodings `cs` at `a` to `out`
/// ([`key_insns`]).
fn key_b(out: &mut Ops, a: usize, kb: &Vec<u8>, cs: &Vec<Vec<u8>>, next: usize, back: usize, fin: usize)
    requires
        1 <= kb@.len() <= 4,
        tw(vv(cs@), 0),
        tri_len(vv(cs@), 0) <= REFW_CAP,
        a + 0x8_0000 < 0x4000_0000,
        next < 0x4000_0000,
        back < 0x4000_0000,
        fin < 0x4000_0000,
        old(out).low(),
    ensures
        final(out).low(),
        final(out)@ == old(out)@ + key_insns(a as int, kb@, vv(cs@), next as int, back as int, fin as int),
{
    let ghost start = old(out)@;
    let n = kb.len();
    let tl = match tri_len_x(cs, 0) {
        Some(x) => x,
        None => {
            proof {
                assert(false);
            }
            0
        },
    };
    let t = a + 8 * n;
    let p0 = t + tl;
    kchk_b(out, a, kb, p0);
    out.push(Op::AddImm { d: 15, n: 15, imm: 1 });
    tri_b(out, t, cs, 0, back, fin);
    pads_b(out, p0, n, next);
    assert(out@ =~= start + key_insns(a as int, kb@, vv(cs@), next as int, back as int, fin as int));
}

/// Appends the wide loop at `lp` over the table `w` to `out`
/// ([`refw_loop_insns`]), its keys `kl` words ([`keys_len_x`]).
pub(crate) fn refw_loop_b(out: &mut Ops, lp: usize, l: &BtLayout, w: &WTable, kl: usize)
    requires
        wtable_ok(*w),
        l.bail,
        kl == keys_len(vv(w.kenc@), vvv(w.cenc@), 0),
        forall|i: int| 0 <= i < w.keys@.len() ==> tri_len(#[trigger] vvv(w.cenc@)[i], 0) <= REFW_CAP,
        lp + 37 + kl + 0x8_0000 < 0x4000_0000,
        l.back < 0x4000_0000,
        old(out).low(),
    ensures
        final(out).low(),
        final(out)@ == old(out)@ + refw_loop_insns(lp as int, l.lay(), w.tk, vv(w.kenc@), vvv(w.cenc@)),
{
    let ghost start = old(out)@;
    let o: usize = if w.tk {
        4
    } else {
        0
    };
    head33_b(out, lp, l, lp + 33 + o + kl, w.tk);
    keys_b(out, lp + 33 + o, w, kl, l.back, lp);
    assert(out@ =~= start + refw_loop_insns(lp as int, l.lay(), w.tk, vv(w.kenc@), vvv(w.cenc@)));
}

/// Appends the wide loop's first 33 words (37 under Turkish casing) at
/// `lp` to `out` ([`refw_head33`]). On a prover of its own: with the
/// Turkish words it neared its rlimit in the module's shared query.
#[verifier::spinoff_prover]
fn head33_b(out: &mut Ops, lp: usize, l: &BtLayout, end: usize, tk: bool)
    requires
        l.bail,
        lp + 37 < 0x4000_0000,
        end < 0x4000_0000,
        l.back < 0x4000_0000,
        old(out).low(),
    ensures
        final(out).low(),
        final(out)@ == old(out)@ + refw_head33(lp as int, l.lay(), end as int, tk),
{
    let ghost start = old(out)@;
    let o: usize = if tk {
        4
    } else {
        0
    };
    let kp = lp + 33 + o;
    out.push(Op::CmpReg { n: 15, m: 14 });
    out.push(bc_x(lp + 1, Cond::Hs, lp + 32 + o));
    out.push(Op::CmpPosLen);
    out.push(bc_x(lp + 3, Cond::Hs, l.back));
    out.push(Op::CmpReg { n: 15, m: 1 });
    out.push(bc_x(lp + 5, Cond::Hs, l.back));
    out.push(Op::LoadUnit { t: 9, m: 15 });
    out.push(Op::CmpWImm { n: 9, imm: 0x80 });
    out.push(bc_x(lp + 8, Cond::Hs, kp));
    if tk {
        // BT-ref-tk: `I` and `i` to the keys too.
        out.push(Op::CmpWImm { n: 9, imm: 0x49 });
        out.push(bc_x(lp + 10, Cond::Eq, kp));
        out.push(Op::CmpWImm { n: 9, imm: 0x69 });
        out.push(bc_x(lp + 12, Cond::Eq, kp));
    }
    let a = lp + 6 + o;
    out.push(Op::LoadUnit { t: 9, m: 2 });
    out.push(Op::CmpWImm { n: 9, imm: 0x80 });
    out.push(bc_x(a + 5, Cond::Lo, a + 15));
    out.push(Op::LoadUnit { t: 9, m: 15 });
    out.push(Op::CmpWImm { n: 9, imm: 0x4b });
    out.push(bc_x(a + 8, Cond::Eq, 6));
    out.push(Op::CmpWImm { n: 9, imm: 0x6b });
    out.push(bc_x(a + 10, Cond::Eq, 6));
    out.push(Op::CmpWImm { n: 9, imm: 0x53 });
    out.push(bc_x(a + 12, Cond::Eq, 6));
    out.push(Op::CmpWImm { n: 9, imm: 0x73 });
    out.push(bc_x(a + 14, Cond::Eq, 6));
    out.push(Op::LoadUnit { t: 10, m: 2 });
    out.push(Op::LoadUnit { t: 11, m: 15 });
    out.push(Op::AddImm { d: 10, n: 10, imm: super::btcheck::FOLD });
    out.push(Op::LoadTable { t: 10, b: 5 });
    out.push(Op::AddImm { d: 11, n: 11, imm: super::btcheck::FOLD });
    out.push(Op::LoadTable { t: 11, b: 5 });
    out.push(Op::CmpTemps);
    out.push(bc_x(lp + 28 + o, Cond::Ne, l.back));
    out.push(Op::IncPos);
    out.push(Op::AddImm { d: 15, n: 15, imm: 1 });
    out.push(b_to_x(lp + 31 + o, lp));
    out.push(b_to_x(lp + 32 + o, end));
    assert(out@ =~= start + refw_head33(lp as int, l.lay(), end as int, tk));
}

/// Appends the table's keys at `a` to `out` ([`keys_insns`]), `kl` words.
#[allow(unused_variables)] // `kl` is read by the proof only
// On a prover of its own: the module's shared query took it toward
// verus/RLIMIT's max-share beside BT-mark part 3's specifications.
#[verifier::spinoff_prover]
fn keys_b(out: &mut Ops, a: usize, w: &WTable, kl: usize, back: usize, fin: usize)
    requires
        wtable_ok(*w),
        kl == keys_len(vv(w.kenc@), vvv(w.cenc@), 0),
        forall|i: int| 0 <= i < w.keys@.len() ==> tri_len(#[trigger] vvv(w.cenc@)[i], 0) <= REFW_CAP,
        a + kl + 0x8_0000 < 0x4000_0000,
        back < 0x4000_0000,
        fin < 0x4000_0000,
        old(out).low(),
    ensures
        final(out).low(),
        final(out)@ == old(out)@ + keys_insns(a as int, vv(w.kenc@), vvv(w.cenc@), 0, back as int, fin as int, b3_pc()),
{
    let ghost start = old(out)@;
    let ghost kes = vv(w.kenc@);
    let ghost cls = vvv(w.cenc@);
    let n = w.keys.len();
    let mut i: usize = 0;
    let mut at: usize = a;
    proof {
        lemma_keys_len(kes, cls, 0);
    }
    while i < n
        invariant
            wtable_ok(*w),
            n == w.keys@.len(),
            kes == vv(w.kenc@),
            cls == vvv(w.cenc@),
            forall|m: int| 0 <= m < n ==> tri_len(#[trigger] cls[m], 0) <= REFW_CAP,
            i <= n,
            at + keys_len(kes, cls, i as int) == a + kl,
            1 <= keys_len(kes, cls, i as int),
            a + kl + 0x8_0000 < 0x4000_0000,
            back < 0x4000_0000,
            fin < 0x4000_0000,
            out.low(),
            start + keys_insns(a as int, kes, cls, 0, back as int, fin as int, b3_pc()) == out@ + keys_insns(
                at as int,
                kes,
                cls,
                i as int,
                back as int,
                fin as int,
                b3_pc(),
            ),
        decreases n - i,
    {
        proof {
            lemma_wtable_cls(w, i as int);
            assert(kes[i as int] == w.kenc@[i as int]@);
            assert(cls[i as int] == vv(w.cenc@[i as int]@));
            lemma_keys_len(kes, cls, i as int + 1);
            lemma_tri_len(0, cls[i as int], 0, 0, 0);
        }
        let kb = &w.kenc[i];
        let cs = &w.cenc[i];
        let tl = match tri_len_x(cs, 0) {
            Some(x) => x,
            None => {
                proof {
                    assert(false);
                }
                0
            },
        };
        let next = at + 8 * kb.len() + tl + 2 * kb.len() - 1;
        key_b(out, at, kb, cs, next, back, fin);
        proof {
            assert(keys_insns(at as int, kes, cls, i as int, back as int, fin as int, b3_pc()) == key_insns(
                at as int,
                kes[i as int],
                cls[i as int],
                next as int,
                back as int,
                fin as int,
            ) + keys_insns(next as int, kes, cls, i + 1, back as int, fin as int, b3_pc()));
        }
        at = next;
        i += 1;
    }
    out.push(b_to_x(at, 6));
    proof {
        assert(keys_insns(at as int, kes, cls, n as int, back as int, fin as int, b3_pc()) == seq![b_to(at as int, 6)]);
    }
    assert(out@ =~= start + keys_insns(a as int, kes, cls, 0, back as int, fin as int, b3_pc()));
}


// ---- The template in layer 1 (BT-refu-wide's `Inst::BackrefWide`) ----

/// Literals `first..first + count` of `lits` are the UTF-8 encodings of
/// the keys `ks`, in order: a `BackrefWide`'s table. Closed, as
/// [`refw_fit`] is, for the proofs that reveal `btsim::inst_ok`: with
/// both open, `btgroup::lemma_end_step` took 70.9% of its rlimit; only
/// this module reads them.
pub(crate) closed spec fn refw_tab(lits: Seq<Vec<u8>>, first: int, count: int, ks: Seq<u32>) -> bool {
    &&& 0 <= first && 0 <= count && first + count <= lits.len()
    &&& ks.len() == count
    &&& forall|m: int| 0 <= m < count ==> wkey(#[trigger] ks[m])
    &&& forall|m: int| 0 <= m < count ==> (#[trigger] lits[first + m])@ == encode_scalar(ks[m])
}

/// The scalar a UTF-8 encoding of two to four units would hold
/// ([`dec_guess_x`]); [`refw_tab`] of [`refw_ks`] checks it by its
/// encoding.
pub(crate) open spec fn dec_guess(v: Seq<u8>) -> u32 {
    if v.len() == 2 {
        (((v[0] & 0x1F) as u32) << 6) | ((v[1] & 0x3F) as u32)
    } else if v.len() == 3 {
        (((v[0] & 0x0F) as u32) << 12) | (((v[1] & 0x3F) as u32) << 6) | ((v[2] & 0x3F) as u32)
    } else if v.len() == 4 {
        (((v[0] & 0x07) as u32) << 18) | (((v[1] & 0x3F) as u32) << 12) | (((v[2] & 0x3F) as u32) << 6) | ((v[3]
            & 0x3F) as u32)
    } else {
        0
    }
}

/// The keys of a `BackrefWide`'s table: the scalar each of its literals
/// holds ([`dec_guess`]); [`refw_tab`] says they are keys it encodes.
pub(crate) open spec fn refw_ks(lits: Seq<Vec<u8>>, first: int, count: int) -> Seq<u32> {
    Seq::new(count as nat, |m: int| dec_guess(lits[first + m]@))
}

/// The words of a `BackrefWide`'s keys the layer takes at most: with its
/// head, charge and loop, a template within `btvalidate::tmpl_len_x`'s
/// bound.
pub(crate) const REFW_KEYS_MAX: usize = 0x8000;

/// Every key's trie within [`REFW_CAP`] and the keys' words within
/// [`REFW_KEYS_MAX`] (what [`keys_len_x`] computes). Closed, as
/// [`refw_tab`] is.
pub(crate) closed spec fn refw_fit(kes: Seq<Seq<u8>>, cls: Seq<Seq<Seq<u8>>>) -> bool {
    &&& forall|i: int| 0 <= i < cls.len() ==> tri_len(#[trigger] cls[i], 0) <= REFW_CAP
    &&& keys_len(kes, cls, 0) <= REFW_KEYS_MAX
}

/// The keys' encodings, the template's `kes`.
pub(crate) open spec fn refw_kes(ks: Seq<u32>) -> Seq<Seq<u8>> {
    Seq::new(ks.len(), |m: int| encode_scalar(ks[m]))
}

/// The keys' classes' encodings under Turkish casing `tk`, the template's
/// `cls`.
pub(crate) open spec fn refw_cls(ks: Seq<u32>, tk: bool) -> Seq<Seq<Seq<u8>>> {
    Seq::new(ks.len(), |m: int| encs(kclass(ks[m], tk)))
}

/// The words of a `BackrefWide`'s template ([`refw_insns`]).
pub(crate) open spec fn refw_len(unset: bool, tk: bool, kes: Seq<Seq<u8>>, cls: Seq<Seq<Seq<u8>>>) -> int {
    (if unset {
        10int
    } else {
        6int
    }) + 33 + tko(tk) + keys_len(kes, cls, 0)
}

/// A `BackrefWide`'s template at `q` for group `g`: BT-ref-iU's head
/// (`btsim::refi_insns`: the slots' loads, an unset group under
/// `PCRE2_MATCH_UNSET_BACKREF` to the end, the span inside the window),
/// then the wide loop ([`refw_loop_insns`]), under Turkish casing `tk`'s
/// compare (BT-ref-tk).
pub(crate) open spec fn refw_insns(
    q: int,
    l: BtLay,
    g: int,
    unset: bool,
    tk: bool,
    kes: Seq<Seq<u8>>,
    cls: Seq<Seq<Seq<u8>>>,
) -> Seq<Insn> {
    let sb = (super::btenc::V0 + 2 * g) as u32;
    let u = if unset {
        4int
    } else {
        0int
    };
    let lp = q + 6 + u;
    let end = q + refw_len(unset, tk, kes, cls);
    seq![Insn::LdrBlk { t: 15, k: sb }, Insn::LdrBlk { t: 14, k: (sb + 1) as u32 }] + (if unset {
        seq![
            Insn::AddImm { d: 11, n: 15, imm: 1 },
            super::btsim::cbx(q + 3, 11, false, end),
            Insn::AddImm { d: 11, n: 14, imm: 1 },
            super::btsim::cbx(q + 5, 11, false, end),
        ]
    } else {
        seq![]
    }) + seq![
        Insn::CmpReg { n: 14, m: 1 },
        bc(q + 3 + u, Cond::Hi, l.back),
        Insn::CmpReg { n: 15, m: 14 },
        bc(q + 5 + u, Cond::Hi, l.back),
    ] + refw_loop_insns(lp, l, tk, kes, cls)
}

/// [`refw_ok`]'s part on the instruction: a group the program has and a
/// table of keys ([`refw_tab`]) whose code fits ([`refw_fit`]).
pub(crate) open spec fn refw_inst_ok(inst: Inst, lits: Seq<Vec<u8>>, captures: u32, tk: bool) -> bool {
    inst matches Inst::BackrefWide { group, first, count, .. } && {
        let ks = refw_ks(lits, first as int, count as int);
        let kt = tk_keys(ks, tk);
        &&& group <= captures
        &&& refw_tab(lits, first as int, count as int, ks)
        &&& refw_fit(refw_kes(kt), refw_cls(kt, tk))
    }
}

/// What layer 1 asks of a `BackrefWide` at `k` (`btsim::inst_ok`'s arm):
/// a group the program has, no resume site, the layout's fold table the
/// program's with the bail class, no `CASELESS_RESTRICT` (Turkish casing
/// takes the compare's Turkish form, BT-ref-tk), and a table of keys
/// ([`refw_tab`]) whose code fits ([`refw_fit`]). The program's part is
/// [`refw_core`].
pub(crate) open spec fn refw_ok(p: Program<u8>, l: BtLay, k: int) -> bool {
    &&& l.site[k] == -1
    &&& super::btsim::fold_ok(p, l)
    &&& l.bail
    &&& refw_core(p, k)
}

/// [`refw_ok`]'s part on the program alone: the instruction, its group
/// and table ([`refw_inst_ok`]), and [`super::btutf::refu_ascii_t`]
/// ([`super::btutf::refu_ascii`] but for Turkish casing, BT-ref-tk).
/// Opaque, so that the proofs that reveal `btsim::inst_ok` for another
/// instruction do not unfold it (arm64 headroom; `btgroup::lemma_end_step`
/// 18.8M with it open, 13.5M opaque); this module reveals it where it
/// reads it.
#[verifier::opaque]
pub(crate) open spec fn refw_core(p: Program<u8>, k: int) -> bool {
    &&& p.insts@[k] is BackrefWide
    &&& refw_inst_ok(p.insts@[k], p.literals@, p.captures, tk_of(p, k))
    &&& super::btutf::refu_ascii_t(p)
}

/// [`refw_core`] does not read the mode (`btsim::lemma_inst_nonutf`).
pub(crate) proof fn lemma_refw_core_nonutf(p: Program<u8>, k: int)
    ensures
        refw_core(super::btsim::nonutf(p), k) == refw_core(p, k),
{
    reveal(refw_core);
}

/// A `BackrefWide`'s body at `q` (`btsim::body_insns`' arm): its
/// template over its table (none without one, which [`refw_ok`]
/// refuses). Closed, as `btwide::lalt_body` is, for the proofs that
/// unfold `body_insns`; [`lemma_refw_body`] unfolds it.
pub(crate) closed spec fn refw_body(p: Program<u8>, l: BtLay, k: int, q: int) -> Seq<Insn> {
    match p.insts@[k] {
        Inst::BackrefWide { group, first, count, .. } => {
            let ks = refw_ks(p.literals@, first as int, count as int);
            let tk = tk_of(p, k);
            let kt = tk_keys(ks, tk);
            if refw_tab(p.literals@, first as int, count as int, ks) {
                refw_insns(q, l, group as int, super::btsim::unset_ok(p), tk, refw_kes(kt), refw_cls(kt, tk))
            } else {
                seq![]
            }
        },
        _ => seq![],
    }
}

/// The facts of a `BackrefWide`'s body (`btcert::body_f`'s arm): its
/// head's, then the wide loop's ([`refw_loop_f`]).
pub(crate) closed spec fn refw_f(p: Program<u8>, k: int) -> Seq<Facts> {
    match p.insts@[k] {
        Inst::BackrefWide { first, count, .. } => {
            let ks = refw_ks(p.literals@, first as int, count as int);
            let tk = tk_of(p, k);
            let kt = tk_keys(ks, tk);
            if refw_tab(p.literals@, first as int, count as int, ks) {
                same(
                    if super::btsim::unset_ok(p) {
                        10
                    } else {
                        6
                    },
                    super::btcert::bd(),
                ) + refw_loop_f(tk, refw_kes(kt), refw_cls(kt, tk))
            } else {
                seq![]
            }
        },
        _ => seq![],
    }
}

/// [`refw_body`] and [`refw_f`] unfolded, for their readers outside this
/// module; both read only the program's instructions, literals and
/// options.
pub(crate) proof fn lemma_refw_body(p: Program<u8>, l: BtLay, k: int)
    ensures
        forall|q: int|
            #[trigger] refw_body(p, l, k, q) == match p.insts@[k] {
                Inst::BackrefWide { group, first, count, .. } => {
                    let ks = refw_ks(p.literals@, first as int, count as int);
                    let tk = tk_of(p, k);
                    let kt = tk_keys(ks, tk);
                    if refw_tab(p.literals@, first as int, count as int, ks) {
                        refw_insns(q, l, group as int, super::btsim::unset_ok(p), tk, refw_kes(kt), refw_cls(kt, tk))
                    } else {
                        seq![]
                    }
                },
                _ => seq![],
            },
{
}

/// [`refw_body`] and [`refw_f`] read only the program's instructions,
/// literals and options (`PCRE2_MATCH_UNSET_BACKREF`,
/// `PCRE2_EXTRA_TURKISH_CASING`).
pub(crate) proof fn lemma_refw_same(p: Program<u8>, r: Program<u8>, l: BtLay, k: int)
    requires
        r.insts == p.insts,
        r.literals == p.literals,
        r.extra_options == p.extra_options,
        super::btsim::unset_ok(r) == super::btsim::unset_ok(p),
    ensures
        forall|q: int| #[trigger] refw_body(r, l, k, q) == refw_body(p, l, k, q),
        refw_f(r, k) == refw_f(p, k),
{
}

/// [`refw_kes`] and [`refw_cls`] are what the loop's lemmas ask of a
/// table; under Turkish casing `I` and `i` come first ([`tk_keys`]), and
/// a table of [`wkey`]s with them is one of [`ckey`]s.
pub(crate) proof fn lemma_refw_tab(ks: Seq<u32>, tk: bool)
    requires
        forall|m: int| 0 <= m < ks.len() ==> wkey(#[trigger] ks[m]),
    ensures
        ({
            let kt = tk_keys(ks, tk);
            &&& refw_kes(kt).len() == kt.len() && refw_cls(kt, tk).len() == kt.len()
            &&& forall|m: int| 0 <= m < kt.len() ==> #[trigger] refw_kes(kt)[m] == encode_scalar(kt[m])
            &&& forall|m: int| 0 <= m < kt.len() ==> #[trigger] refw_cls(kt, tk)[m] == encs(kclass(kt[m], tk))
            &&& forall|m: int| 0 <= m < kt.len() ==> ckey(#[trigger] kt[m], tk)
        }),
{
    let kt = tk_keys(ks, tk);
    assert forall|m: int| 0 <= m < kt.len() implies ckey(#[trigger] kt[m], tk) by {
        if tk && m >= 2 {
            assert(kt[m] == ks[m - 2]);
        }
    }
}

/// A `BackrefWide`'s template at `q` ([`refw_insns`]) past its two
/// loads, at `q + 2`, with `b` and `e` in x15 and x14: an unset group
/// under `PCRE2_MATCH_UNSET_BACKREF` to the end where it was, a span not
/// inside the window to the backtrack routine, else the wide loop
/// ([`lemma_refw_loop`]): to the end where the compare ([`refw_walk`])
/// goes on, to the backtrack routine where it fails, to the bail exit
/// where it bails.
#[verifier::spinoff_prover]
pub(crate) proof fn lemma_refw_from(
    is: Seq<Insn>,
    c: Bm,
    mem: BMem,
    q: int,
    l: BtLay,
    g: int,
    unset: bool,
    tk: bool,
    ks: Seq<u32>,
) -> (r: (nat, Bm))
    requires
        at_code(is, q, refw_insns(q, l, g, unset, tk, refw_kes(ks), refw_cls(ks, tk))),
        c.m.pc == q + 2,
        l.bail,
        forall|m: int| 0 <= m < ks.len() ==> ckey(#[trigger] ks[m], tk),
        regs_ok(c.m),
        0 <= q,
        b3_pc() < q,
        place(q + refw_len(unset, tk, refw_kes(ks), refw_cls(ks, tk))),
        place(l.back),
        l.back != b3_pc(),
        0 <= l.back < is.len(),
        is[l.back] != (Insn::CmpReg { n: 15, m: 14 }),
        mem.fold.len() == 256,
        fold_apart(mem.fold),
        c.m.x[1] == mem.subj.len(),
        c.m.x[1] < 0x8000_0000_0000_0000,
        0 <= c.m.x[2] <= c.m.x[1],
    ensures
        ({
            let b = c.m.x[15];
            let e = c.m.x[14];
            let pos = c.m.x[2];
            let end = q + refw_len(unset, tk, refw_kes(ks), refw_cls(ks, tk));
            let none = b == u64::MAX as int || e == u64::MAX as int;
            &&& r.0 >= 1
            &&& exec_b(is, c, mem, r.0) == Some(r.1)
            &&& kept_ref(r.1, c)
            &&& unset && none ==> r.1.m.pc == end && r.1.m.x[2] == pos
            &&& !(unset && none) && !(0 <= b <= e <= c.m.x[1]) ==> r.1.m.pc == l.back
            &&& !(unset && none) && 0 <= b <= e <= c.m.x[1] ==> refw_out(
                refw_walk(mem.fold, tk, ks, mem.subj, mem.subj, pos, b, e),
                r.1.m.pc,
                r.1.m.x[2],
                end,
                l.back,
            )
        }),
{
    let kes = refw_kes(ks);
    let cls = refw_cls(ks, tk);
    let x = c.m.x;
    let sb = (super::btenc::V0 + 2 * g) as u32;
    let b = x[15];
    let e = x[14];
    let pos = x[2];
    let u = if unset {
        4int
    } else {
        0int
    };
    let lp = q + 6 + u;
    let end = q + refw_len(unset, tk, kes, cls);
    assert(end == refw_end(lp, tk, kes, cls));
    lemma_keys_len(kes, cls, 0);
    let ld = seq![Insn::LdrBlk { t: 15, k: sb }, Insn::LdrBlk { t: 14, k: (sb + 1) as u32 }];
    let un = if unset {
        seq![
            Insn::AddImm { d: 11, n: 15, imm: 1 },
            super::btsim::cbx(q + 3, 11, false, end),
            Insn::AddImm { d: 11, n: 14, imm: 1 },
            super::btsim::cbx(q + 5, 11, false, end),
        ]
    } else {
        seq![]
    };
    let chk = seq![
        Insn::CmpReg { n: 14, m: 1 },
        bc(q + 3 + u, Cond::Hi, l.back),
        Insn::CmpReg { n: 15, m: 14 },
        bc(q + 5 + u, Cond::Hi, l.back),
    ];
    let lpi = refw_loop_insns(lp, l, tk, kes, cls);
    assert(refw_insns(q, l, g, unset, tk, kes, cls) == ld + un + chk + lpi);
    lemma_at_code_split(is, q, ld + un + chk, lpi);
    lemma_at_code_split(is, q, ld + un, chk);
    lemma_at_code_split(is, q, ld, un);
    assert(ld.len() == 2 && un.len() == u && chk.len() == 4);
    // An unset slot, under `PCRE2_MATCH_UNSET_BACKREF`.
    let mut k: nat = 0;
    let mut ck = c;
    if unset {
        lemma_at(is, q + 2, un, 0);
        lemma_at(is, q + 2, un, 1);
        lemma_at(is, q + 2, un, 2);
        lemma_at(is, q + 2, un, 3);
        super::btrefi::lemma_wrap1(b);
        super::btrefi::lemma_wrap1(e);
        lemma_s_addimm(is, c, mem, 11, 15, 1);
        let c3 = exec_b(is, c, mem, 1)->0;
        super::btrep::lemma_s_cbx(is, c3, mem, 11, false, end);
        let c4 = exec_b(is, c3, mem, 1)->0;
        lemma_then(is, c, c3, c4, mem, 1, 1);
        if b == u64::MAX as int {
            return (2, c4);
        }
        lemma_s_addimm(is, c4, mem, 11, 14, 1);
        let c5 = exec_b(is, c4, mem, 1)->0;
        super::btrep::lemma_s_cbx(is, c5, mem, 11, false, end);
        let c6 = exec_b(is, c5, mem, 1)->0;
        lemma_then(is, c, c4, c5, mem, 2, 1);
        lemma_then(is, c, c5, c6, mem, 3, 1);
        if e == u64::MAX as int {
            return (4, c6);
        }
        k = 4;
        ck = c6;
    }
    assert(exec_b(is, c, mem, k) == Some(ck));
    assert(ck.m.pc == q + 2 + u && ck.m.x[15] == b && ck.m.x[14] == e && ck.m.x[2] == pos && ck.m.x[1] == x[1]);
    assert(kept_ref(ck, c));
    // The span inside the window.
    let a = q + 2 + u;
    lemma_at(is, a, chk, 0);
    lemma_at(is, a, chk, 1);
    lemma_at(is, a, chk, 2);
    lemma_at(is, a, chk, 3);
    lemma_s_cmpreg(is, ck, mem, 14, 1);
    let d1 = exec_b(is, ck, mem, 1)->0;
    lemma_s_bc(is, d1, mem, Cond::Hi, l.back);
    let d2 = exec_b(is, d1, mem, 1)->0;
    lemma_then(is, c, ck, d1, mem, k, 1);
    lemma_then(is, c, d1, d2, mem, k + 1, 1);
    if e > x[1] {
        return (k + 2, d2);
    }
    lemma_s_cmpreg(is, d2, mem, 15, 14);
    let d3 = exec_b(is, d2, mem, 1)->0;
    lemma_s_bc(is, d3, mem, Cond::Hi, l.back);
    let d4 = exec_b(is, d3, mem, 1)->0;
    lemma_then(is, c, d2, d3, mem, k + 2, 1);
    lemma_then(is, c, d3, d4, mem, k + 3, 1);
    if b > e {
        return (k + 4, d4);
    }
    // The wide loop.
    assert(d4.m.pc == lp && d4.m.x == ck.m.x);
    assert(at_code(is, lp, lpi));
    lemma_loop_split(is, lp, l, tk, kes, cls);
    lemma_at(is, lp, refw_hd6(lp, l, tk), 0);
    assert(l.back != lp);
    assert(refw_pre(is, d4, mem, lp, l, tk, ks, kes, cls));
    let (j, d) = lemma_refw_loop(is, d4, mem, lp, l, tk, ks, kes, cls);
    lemma_then(is, c, d4, d, mem, k + 4, j);
    assert forall|r: int| 0 <= r < 32 && r != 2 && r != 9 && r != 10 && r != 11 && r != 14 && r != 15 implies #[trigger] d.m.x[r]
        == c.m.x[r] by {
        assert(d.m.x[r] == d4.m.x[r]);
        assert(d4.m.x[r] == ck.m.x[r]);
    }
    (k + 4 + j, d)
}



/// [`refw_insns`]' length is [`refw_len`].
pub(crate) proof fn lemma_refw_insns_len(q: int, l: BtLay, g: int, unset: bool, tk: bool, ks: Seq<u32>)
    requires
        forall|m: int| 0 <= m < ks.len() ==> ckey(#[trigger] ks[m], tk),
    ensures
        refw_insns(q, l, g, unset, tk, refw_kes(ks), refw_cls(ks, tk)).len() == refw_len(
            unset,
            tk,
            refw_kes(ks),
            refw_cls(ks, tk),
        ),
{
    let kes = refw_kes(ks);
    let cls = refw_cls(ks, tk);
    let u = if unset {
        4int
    } else {
        0int
    };
    let lp = q + 6 + u;
    let kp = refw_kp(lp, tk);
    assert forall|m: int| 0 <= m < kes.len() implies 1 <= (#[trigger] kes[m]).len() by {
        lemma_ckey(ks[m], tk);
    }
    lemma_keys_ilen(kp, kes, cls, 0, l.back, lp, b3_pc());
    assert(refw_hd6(lp, l, tk).len() == 6);
    assert(bail_tk(lp + 6, kp, tk).len() == tko(tk));
    assert(refw_bail_insns(lp + 6, kp, tk).len() == 15 + tko(tk));
    assert(refi_cmp_insns(lp + 21 + tko(tk), lp, l).len() == 11);
    assert(refw_head33(lp, l, kp + keys_len(kes, cls, 0), tk).len() == 33 + tko(tk));
}

/// A `BackrefWide`'s template at `q` ([`refw_insns`]) from its first
/// word: the group's slots' words loaded into x15 and x14, then
/// [`lemma_refw_from`].
#[verifier::spinoff_prover]
pub(crate) proof fn lemma_refw(
    is: Seq<Insn>,
    c: Bm,
    mem: BMem,
    q: int,
    l: BtLay,
    g: int,
    unset: bool,
    tk: bool,
    ks: Seq<u32>,
) -> (r: (nat, Bm))
    requires
        at_code(is, q, refw_insns(q, l, g, unset, tk, refw_kes(ks), refw_cls(ks, tk))),
        c.m.pc == q,
        l.bail,
        forall|m: int| 0 <= m < ks.len() ==> ckey(#[trigger] ks[m], tk),
        regs_ok(c.m),
        0 <= q,
        b3_pc() < q,
        place(q + refw_len(unset, tk, refw_kes(ks), refw_cls(ks, tk))),
        place(l.back),
        l.back != b3_pc(),
        0 <= l.back < is.len(),
        is[l.back] != (Insn::CmpReg { n: 15, m: 14 }),
        mem.fold.len() == 256,
        fold_apart(mem.fold),
        c.m.x[1] == mem.subj.len(),
        c.m.x[1] < 0x8000_0000_0000_0000,
        0 <= c.m.x[2] <= c.m.x[1],
        0 <= g,
        super::btenc::V0 + 2 * g + 1 < c.blk.len(),
        super::btenc::V0 + 2 * g + 1 < 0x1000,
        0 <= c.blk[super::btenc::V0 + 2 * g] < m64(),
        0 <= c.blk[super::btenc::V0 + 2 * g + 1] < m64(),
    ensures
        ({
            let b = c.blk[super::btenc::V0 + 2 * g];
            let e = c.blk[super::btenc::V0 + 2 * g + 1];
            let pos = c.m.x[2];
            let end = q + refw_len(unset, tk, refw_kes(ks), refw_cls(ks, tk));
            let none = b == u64::MAX as int || e == u64::MAX as int;
            &&& r.0 >= 1
            &&& exec_b(is, c, mem, r.0) == Some(r.1)
            &&& kept_ref(r.1, c)
            &&& unset && none ==> r.1.m.pc == end && r.1.m.x[2] == pos
            &&& !(unset && none) && !(0 <= b <= e <= c.m.x[1]) ==> r.1.m.pc == l.back
            &&& !(unset && none) && 0 <= b <= e <= c.m.x[1] ==> refw_out(
                refw_walk(mem.fold, tk, ks, mem.subj, mem.subj, pos, b, e),
                r.1.m.pc,
                r.1.m.x[2],
                end,
                l.back,
            )
        }),
{
    let kes = refw_kes(ks);
    let cls = refw_cls(ks, tk);
    let sb = (super::btenc::V0 + 2 * g) as u32;
    let ld = seq![Insn::LdrBlk { t: 15, k: sb }, Insn::LdrBlk { t: 14, k: (sb + 1) as u32 }];
    let rest = refw_insns(q, l, g, unset, tk, kes, cls).subrange(2, refw_insns(q, l, g, unset, tk, kes, cls).len() as int);
    assert(refw_insns(q, l, g, unset, tk, kes, cls) == ld + rest);
    lemma_at_code_split(is, q, ld, rest);
    lemma_at(is, q, ld, 0);
    lemma_at(is, q, ld, 1);
    assert(sb as int == super::btenc::V0 + 2 * g && (sb + 1) as u32 as int == super::btenc::V0 + 2 * g + 1);
    super::btrun::lemma_s_ldr(is, c, mem, 15, sb);
    let c1 = exec_b(is, c, mem, 1)->0;
    super::btrun::lemma_s_ldr(is, c1, mem, 14, (sb + 1) as u32);
    let c2 = exec_b(is, c1, mem, 1)->0;
    lemma_then(is, c, c1, c2, mem, 1, 1);
    assert(c2.m.pc == q + 2);
    let (j, d) = lemma_refw_from(is, c2, mem, q, l, g, unset, tk, ks);
    lemma_then(is, c, c2, d, mem, 2, j);
    assert forall|r: int| 0 <= r < 32 && r != 2 && r != 9 && r != 10 && r != 11 && r != 14 && r != 15 implies #[trigger] d.m.x[r]
        == c.m.x[r] by {
        assert(d.m.x[r] == c2.m.x[r]);
        assert(c2.m.x[r] == c1.m.x[r]);
    }
    ((2 + j) as nat, d)
}

/// The backtrack routine's first word (`sub x16, x6, #..`) is neither the
/// wide loop's first (`cmp x15, x14`) nor the bail exit's, so the
/// template's run ([`lemma_refw`]) may tell them apart.
proof fn lemma_back_apart(is: Seq<Insn>, p: Program<u8>, l: BtLay)
    requires
        super::btsim::bt_code(is, p, l),
    ensures
        0 <= l.back < is.len(),
        is[l.back] != (Insn::CmpReg { n: 15, m: 14 }),
        l.back != b3_pc(),
{
    reveal(super::btsim::back_insns);
    lemma_at(is, l.back, super::btsim::back_insns(l), 0);
    lemma_at(is, 0, super::btsim::prologue_insns(l), 6);
}

/// `btutf::reads_ascii`'s step at a `BackrefWide`: the reads of where it
/// goes.
proof fn lemma_reads_refw(
    p: Program<u8>,
    v: crate::vm::spec::AttemptView<u8>,
    cfg: crate::vm::spec::Config,
    st: Seq<crate::vm::spec::ChoiceC>,
    f: nat,
)
    requires
        f >= 1,
        0 <= cfg.pc < p.insts@.len(),
        p.insts@[cfg.pc] is BackrefWide,
    ensures
        super::btutf::reads_ascii(p, v, cfg, st, f) == match crate::vm::spec::ref_next_c(p, v, cfg, p.insts@[cfg.pc]) {
            Some(Some(e)) => super::btutf::reads_ascii(p, v, crate::vm::spec::moved(cfg, cfg.pc + 1, e), st, (f - 1) as nat),
            Some(None) => super::btutf::reads_back(p, v, st, (f - 1) as nat),
            None => true,
        },
{
    reveal_with_fuel(super::btutf::reads_ascii, 1);
}

/// A `BackrefWide`'s body (`btsim::body_insns`' arm, [`refw_body`]): to
/// the next head at `spec_wview::refw_end_c`'s position where the
/// reference goes on, else to the backtrack routine, one `vm_run_cs` step
/// either way, or to the bail exit (JS3' for the arm; BT-refu-wide). It
/// reads no unit through the class map, so its read set is the next
/// term's (`btutf::reads_ascii`'s arm).
#[verifier::spinoff_prover]
pub(crate) proof fn lemma_body_refw(
    is: Seq<Insn>,
    mem: BMem,
    p: Program<u8>,
    l: BtLay,
    v: crate::vm::spec::AttemptView<u8>,
    c: Bm,
    cfg: crate::vm::spec::Config,
    st: Seq<crate::vm::spec::ChoiceC>,
    f: nat,
) -> (w: super::btnative::Way)
    requires
        super::btsim::bt_code(is, p, l),
        super::btnative::at_body(c, mem, p, l, v, cfg, st, f),
        p.insts@[cfg.pc] is BackrefWide,
        v.whole == v.s,
    ensures
        super::btnative::way_ok(is, mem, p, l, v, c, w, super::btnative::run_t(p, l, v, mem, cfg, st, f)),
        l.bail ==> super::btnative::way_reads(p, v, w, super::btutf::reads_ascii(p, v, cfg, st, f)),
{
    hide(super::btsim::unit_ok);
    hide(super::btsim::body_insns);
    let k = cfg.pc;
    let q = c.m.pc;
    let inst = p.insts@[k];
    assert(super::btsim::inst_ok(p, l, k));
    assert(refw_ok(p, l, k)) by {
        reveal(super::btsim::inst_ok);
    }
    reveal(refw_core);
    lemma_body_refw_eq(p, l, k, q);
    let (g, first, count) = match inst {
        Inst::BackrefWide { group, first, count, .. } => (group as int, first as int, count as int),
        _ => (0, 0, 0),
    };
    let ks0 = refw_ks(p.literals@, first, count);
    assert(refw_tab(p.literals@, first, count, ks0));
    let tk = tk_of(p, k);
    let ks = tk_keys(ks0, tk);
    lemma_refw_tab(ks0, tk);
    let kes = refw_kes(ks);
    let cls = refw_cls(ks, tk);
    let unset = super::btsim::unset_ok(p);
    let end = q + refw_len(unset, tk, kes, cls);
    let x2 = c.m.x[2];
    super::btnative::lemma_body_code(is, p, l, k);
    super::btnative::lemma_charges(p, l, k);
    assert(super::btsim::falls(p, k));
    assert(k + 1 < p.insts@.len());
    super::btnative::lemma_charges(p, l, k + 1);
    assert(refw_body(p, l, k, q) == refw_insns(q, l, g, unset, tk, kes, cls));
    lemma_refw_insns_len(q, l, g, unset, tk, ks);
    assert(l.heads[k + 1] == end);
    assert(mem.fold == l.fold);
    // The slots' words, loaded.
    let jb = 2 * g;
    assert(l.nslots == 2 * (p.captures + 1));
    assert(0 <= jb && jb + 1 < l.nslots);
    assert(c.blk[super::btenc::V0 + jb] == super::btrun::enc_slot(cfg.slots[jb]));
    assert(c.blk[super::btenc::V0 + (jb + 1)] == super::btrun::enc_slot(cfg.slots[jb + 1]));
    assert(super::btenc::V0 + 2 * g + 1 == super::btenc::V0 + (jb + 1));
    super::btnative::lemma_heads_ge(is, p, l, k);
    assert(b3_pc() < super::btsim::head0_pc());
    lemma_back_apart(is, p, l);
    let (j, d) = lemma_refw(is, c, mem, q, l, g, unset, tk, ks);
    let b = c.blk[super::btenc::V0 + 2 * g];
    let e = c.blk[super::btenc::V0 + 2 * g + 1];
    // The bail exit.
    if d.m.pc == b3_pc() {
        super::btnative::lemma_heads_ge(is, p, l, k);
        return super::btnative::Way { j, e: d, nx: super::btnative::Nx::B3 };
    }
    let f1 = (f - 1) as nat;
    // BT-refc: the instruction's own case options.
    let x = inst->BackrefWide_extra;
    let opts = CaseOpts::spec_from_extra(x);
    assert((opts.restrict ==> !opts.turkish) && opts.turkish == tk);
    assert(crate::vm::spec::ref_next_c(p, v, cfg, inst) == Some(crate::vm::spec_wview::refw_end_c(p, v, cfg, g, x)));
    crate::vm::spec_csm::lemma_run_csm_ref(p, l.ctx, v, mem.last, cfg, st, f1);
    crate::vm::spec::lemma_ref_next_c(p, v, cfg, inst);
    assert(f1 + 1 == f);
    lemma_reads_refw(p, v, cfg, st, f);
    if let (Some(sb), Some(se)) = (cfg.slots[jb], cfg.slots[jb + 1]) {
        assert(crate::vm::spec::ref_span_c(cfg.slots, g) == Some((sb, se)));
        assert(b == sb && e == se);
        if 0 <= b <= e <= v.s.len() {
            lemma_refw_walk(mem.fold, ks, opts, v.s, v.s, b, e, x2);
        }
    } else {
        assert(crate::vm::spec::ref_span_c(cfg.slots, g) is None);
        if !unset {
            assert(b == u64::MAX as int || e == u64::MAX as int);
        }
    }
    super::btnative::lemma_core_vars(c, d, mem, p, l, v, st);
    match crate::vm::spec_wview::refw_end_c(p, v, cfg, g, x) {
        Some(e2) => {
            let n2 = crate::vm::spec::moved(cfg, k + 1, e2);
            assert(d.m.pc == l.heads[k + 1] && d.m.x[2] == e2);
            super::btnative::lemma_moved_vars(c.blk, l, cfg, k + 1, e2);
            assert(d.m.x[8] == c.m.x[8]);
            assert(super::check::w32(d.m.x[8]) + super::btnative::pend(l, k + 1) <= f1);
            assert(super::btnative::at_head(d, mem, p, l, v, n2, st, f1));
            super::btnative::Way { j, e: d, nx: super::btnative::Nx::Head(n2, st, f1) }
        },
        None => {
            assert(d.m.pc == l.back);
            assert(super::btnative::at_back(d, mem, p, l, v, st, f1));
            super::btnative::Way { j, e: d, nx: super::btnative::Nx::Back(st, f1) }
        },
    }
}

// ---- Layer 1's arms (BT-refu-wide) ----

/// The words of a `BackrefWide`'s body ([`refw_body`]), as
/// `btvalidate::tmpl_len` counts them.
pub(crate) closed spec fn refw_blen(p: Program<u8>, k: int) -> int {
    match p.insts@[k] {
        Inst::BackrefWide { first, count, .. } => {
            let ks = refw_ks(p.literals@, first as int, count as int);
            let tk = tk_of(p, k);
            let kt = tk_keys(ks, tk);
            if refw_tab(p.literals@, first as int, count as int, ks) {
                refw_len(super::btsim::unset_ok(p), tk, refw_kes(kt), refw_cls(kt, tk))
            } else {
                0
            }
        },
        _ => 0,
    }
}

/// A table's keys' encodings and their classes' are one to four units.
proof fn lemma_refw_kes(ks: Seq<u32>, tk: bool)
    requires
        forall|m: int| 0 <= m < ks.len() ==> ckey(#[trigger] ks[m], tk),
    ensures
        forall|m: int| 0 <= m < refw_kes(ks).len() ==> 1 <= (#[trigger] refw_kes(ks)[m]).len() <= 4,
        forall|m: int, q: int|
            0 <= m < refw_cls(ks, tk).len() && 0 <= q < refw_cls(ks, tk)[m].len() ==> 1 <= (
            #[trigger] refw_cls(ks, tk)[m][q]).len() <= 4,
{
    assert forall|m: int| 0 <= m < refw_kes(ks).len() implies 1 <= (#[trigger] refw_kes(ks)[m]).len() <= 4 by {
        lemma_ckey(ks[m], tk);
    }
    assert forall|m: int, q: int| 0 <= m < refw_cls(ks, tk).len() && 0 <= q < refw_cls(ks, tk)[m].len() implies 1 <= (
    #[trigger] refw_cls(ks, tk)[m][q]).len() <= 4 by {
        let ms = kclass(ks[m], tk);
        lemma_ckey(ks[m], tk);
        assert(is_scalar(ms[q]));
        assert(refw_cls(ks, tk)[m][q] == encode_scalar(ms[q]));
        lemma_enc_len(ms[q]);
    }
}

/// A `BackrefWide`'s body and its facts (`btsim::body_insns`',
/// `btcert::body_f`'s arms): its template's and as many facts, from
/// `btcert::bd`.
pub(crate) proof fn lemma_body_refw_eq(p: Program<u8>, l: BtLay, k: int, q: int)
    requires
        0 <= k < p.insts@.len(),
        p.insts@[k] is BackrefWide,
    ensures
        super::btsim::body_insns(p, l, k, q) == refw_body(p, l, k, q),
        super::btcert::body_f(p, l, k) == refw_f(p, k),
        refw_f(p, k).len() == refw_body(p, l, k, q).len() == refw_blen(p, k),
        refw_f(p, k).len() > 0 ==> refw_f(p, k)[0] == super::btcert::bd(),
        refw_ok(p, l, k) ==> refw_body(p, l, k, q).len() > 0,
{
    reveal(super::btcert::body_f);
    reveal(refw_core);
    let inst = p.insts@[k];
    let g = inst->BackrefWide_group as int;
    let first = inst->BackrefWide_first as int;
    let count = inst->BackrefWide_count as int;
    let ks0 = refw_ks(p.literals@, first, count);
    if refw_tab(p.literals@, first, count, ks0) {
        let tk = tk_of(p, k);
        let ks = tk_keys(ks0, tk);
        lemma_refw_tab(ks0, tk);
        let kes = refw_kes(ks);
        let cls = refw_cls(ks, tk);
        let unset = super::btsim::unset_ok(p);
        lemma_refw_kes(ks, tk);
        lemma_refw_insns_len(q, l, g, unset, tk, ks);
        lemma_keys_f_len(kes, cls, 0);
        let h = same(
            if unset {
                10
            } else {
                6
            },
            super::btcert::bd(),
        );
        assert(refi_loop_f(true).len() == 32);
        assert(refw_head33_f(tk).len() == 33 + tko(tk));
        assert(refw_f(p, k) == h + refw_loop_f(tk, kes, cls));
        assert(refw_f(p, k)[0] == h[0]);
    }
}

/// A `BackrefWide`'s body at `q` is certified (JS1, JS2): BT-ref-iU's
/// head (`btcert::lemma_ref_pre`), then the wide loop
/// ([`lemma_refw_loop_cert`]).
#[verifier::spinoff_prover]
pub(crate) proof fn lemma_body_refw_cert(
    is: Seq<Insn>,
    fs: Seq<Facts>,
    sh: Shape,
    l: BtLay,
    p: Program<u8>,
    k: int,
    q: int,
    e: int,
)
    requires
        super::btcert::body_pre(is, fs, sh, l, p, k, q, e),
        p.insts@[k] is BackrefWide,
    ensures
        forall|x: int| q <= x < e ==> #[trigger] lok(is, fs, sh, x),
{
    lemma_body_refw_eq(p, l, k, q);
    assert(refw_ok(p, l, k)) by {
        reveal(super::btsim::inst_ok);
    }
    reveal(refw_core);
    let inst = p.insts@[k];
    let g = inst->BackrefWide_group as int;
    let first = inst->BackrefWide_first as int;
    let count = inst->BackrefWide_count as int;
    let ks0 = refw_ks(p.literals@, first, count);
    assert(refw_tab(p.literals@, first, count, ks0));
    let tk = tk_of(p, k);
    let ks = tk_keys(ks0, tk);
    lemma_refw_tab(ks0, tk);
    let kes = refw_kes(ks);
    let cls = refw_cls(ks, tk);
    let unset = super::btsim::unset_ok(p);
    let u = if unset {
        4int
    } else {
        0int
    };
    let end = q + refw_len(unset, tk, kes, cls);
    lemma_refw_insns_len(q, l, g, unset, tk, ks);
    assert(refw_body(p, l, k, q) == refw_insns(q, l, g, unset, tk, kes, cls));
    assert(e == end);
    assert(refw_f(p, k) == same(6 + u, super::btcert::bd()) + refw_loop_f(tk, kes, cls));
    // The head and the loop over the table's words, on a prover of
    // their own (rlimit headroom, #2324).
    lemma_refw_cert_at(is, fs, sh, l, q, g, unset, tk, ks);
}

/// [`lemma_body_refw_cert`] past the instruction: the words of
/// [`refw_insns`] at `q` for group `g` over the keys `ks`, with its
/// facts, are certified.
#[verifier::spinoff_prover]
proof fn lemma_refw_cert_at(
    is: Seq<Insn>,
    fs: Seq<Facts>,
    sh: Shape,
    l: BtLay,
    q: int,
    g: int,
    unset: bool,
    tk: bool,
    ks: Seq<u32>,
)
    requires
        lctx(is, fs, sh, l),
        l.bail,
        8 <= q,
        super::btenc::V0 <= super::btenc::V0 + 2 * g && super::btenc::V0 + 2 * g + 1 < sh.bw,
        forall|m: int| 0 <= m < ks.len() ==> ckey(#[trigger] ks[m], tk),
        at_code(is, q, refw_insns(q, l, g, unset, tk, refw_kes(ks), refw_cls(ks, tk))),
        at_f(
            fs,
            q,
            same(
                if unset {
                    10
                } else {
                    6
                },
                super::btcert::bd(),
            ) + refw_loop_f(tk, refw_kes(ks), refw_cls(ks, tk)),
        ),
        q + refw_len(unset, tk, refw_kes(ks), refw_cls(ks, tk)) <= l.back,
        sub(fs[q + refw_len(unset, tk, refw_kes(ks), refw_cls(ks, tk))], hd()),
    ensures
        forall|x: int| q <= x < q + refw_len(unset, tk, refw_kes(ks), refw_cls(ks, tk)) ==> #[trigger] lok(is, fs, sh, x),
{
    let kes = refw_kes(ks);
    let cls = refw_cls(ks, tk);
    let u = if unset {
        4int
    } else {
        0int
    };
    let lp = q + 6 + u;
    let end = q + refw_len(unset, tk, kes, cls);
    lemma_refw_kes(ks, tk);
    lemma_keys_len(kes, cls, 0);
    lemma_keys_f_len(kes, cls, 0);
    assert(end == refw_end(lp, tk, kes, cls));
    let sb = super::btenc::V0 + 2 * g;
    let ld = seq![Insn::LdrBlk { t: 15, k: sb as u32 }, Insn::LdrBlk { t: 14, k: (sb + 1) as u32 }];
    let un: Seq<Insn> = if unset {
        seq![
            Insn::AddImm { d: 11, n: 15, imm: 1 },
            super::btsim::cbx(q + 3, 11, false, end),
            Insn::AddImm { d: 11, n: 14, imm: 1 },
            super::btsim::cbx(q + 5, 11, false, end),
        ]
    } else {
        seq![]
    };
    let chk = seq![
        Insn::CmpReg { n: 14, m: 1 },
        bc(q + 3 + u, Cond::Hi, l.back),
        Insn::CmpReg { n: 15, m: 14 },
        bc(q + 5 + u, Cond::Hi, l.back),
    ];
    let lpi = refw_loop_insns(lp, l, tk, kes, cls);
    assert(refw_insns(q, l, g, unset, tk, kes, cls) == (ld + un) + chk + lpi);
    lemma_at_code_split(is, q, (ld + un) + chk, lpi);
    let hf = same(6 + u, super::btcert::bd());
    lemma_at_f_split(fs, q, hf, refw_loop_f(tk, kes, cls));
    lemma_same(fs, q, 6 + u, super::btcert::bd());
    assert(refi_loop_f(true).len() == 32);
    assert(refw_head33_f(tk).len() == 33 + tko(tk));
    assert(fs[lp + 0] == refw_loop_f(tk, kes, cls)[0]);
    assert(refw_loop_f(tk, kes, cls)[0] == refi_loop_f(true)[0]);
    super::btcert::lemma_ref_pre(is, fs, sh, l, q, sb, unset, end, l.back);
    lemma_refw_loop_cert(is, fs, sh, l, lp, tk, kes, cls);
}

/// [`lemma_tmpl_len`](super::btvalidate::lemma_tmpl_len) for a
/// `BackrefWide`.
pub(crate) proof fn lemma_tmpl_len_refw(p: Program<u8>, l: BtLay, k: int)
    requires
        0 <= k < p.insts@.len(),
        p.insts@[k] is BackrefWide,
    ensures
        super::btsim::tmpl(p, l, k).len() == super::btvalidate::tmpl_len(p, l, k),
{
    reveal(super::btsim::tmpl);
    lemma_body_refw_eq(p, l, k, l.heads[k] + super::btsim::chg_len(l.chg[k]));
}

/// A `BackrefWide`'s body holds only what a pattern may put in the words
/// (JS7): BT-ref-iU's head's, then the wide loop's
/// ([`lemma_refw_lowered`]).
pub(crate) proof fn lemma_refw_body_lowered(p: Program<u8>, l: BtLay, k: int, q: int)
    requires
        0 <= k < p.insts@.len(),
        p.insts@[k] is BackrefWide,
    ensures
        super::btlowered::lowered(refw_body(p, l, k, q), super::btlowered::cx(l)),
{
    let c = super::btlowered::cx(l);
    let inst = p.insts@[k];
    let g = inst->BackrefWide_group as int;
    let first = inst->BackrefWide_first as int;
    let count = inst->BackrefWide_count as int;
    let ks0 = refw_ks(p.literals@, first, count);
    if refw_tab(p.literals@, first, count, ks0) {
        let tk = tk_of(p, k);
        let ks = tk_keys(ks0, tk);
        lemma_refw_tab(ks0, tk);
        let kes = refw_kes(ks);
        let cls = refw_cls(ks, tk);
        let unset = super::btsim::unset_ok(p);
        let u = if unset {
            4int
        } else {
            0int
        };
        let lp = q + 6 + u;
        let end = q + refw_len(unset, tk, kes, cls);
        let sb = (super::btenc::V0 + 2 * g) as u32;
        let hd_ = seq![Insn::LdrBlk { t: 15, k: sb }, Insn::LdrBlk { t: 14, k: (sb + 1) as u32 }] + (if unset {
            seq![
                Insn::AddImm { d: 11, n: 15, imm: 1 },
                super::btsim::cbx(q + 3, 11, false, end),
                Insn::AddImm { d: 11, n: 14, imm: 1 },
                super::btsim::cbx(q + 5, 11, false, end),
            ]
        } else {
            seq![]
        }) + seq![
            Insn::CmpReg { n: 14, m: 1 },
            bc(q + 3 + u, Cond::Hi, l.back),
            Insn::CmpReg { n: 15, m: 14 },
            bc(q + 5 + u, Cond::Hi, l.back),
        ];
        let lpi = refw_loop_insns(lp, l, tk, kes, cls);
        assert(refw_body(p, l, k, q) == hd_ + lpi);
        assert(super::btlowered::lowered(hd_, c)) by {
            assert forall|j: int| 0 <= j < hd_.len() implies super::templates::from_program_bt(#[trigger] hd_[j], c) by {}
        }
        lemma_refw_lowered(lp, l, tk, ks, kes, cls, c);
        super::btlowered::lemma_cat(hd_, lpi, c);
    } else {
        assert(refw_body(p, l, k, q) == Seq::<Insn>::empty());
        assert(super::btlowered::lowered(refw_body(p, l, k, q), c)) by {
            assert forall|j: int| 0 <= j < refw_body(p, l, k, q).len() implies super::templates::from_program_bt(
                #[trigger] refw_body(p, l, k, q)[j],
                c,
            ) by {}
        }
    }
}

/// A `BackrefWide`'s body at `q` keeps the flags rule (`op::aflags_ok`),
/// on to its end: BT-ref-iU's head's words, then the wide loop's
/// ([`lemma_refw_flags`]).
#[verifier::spinoff_prover]
pub(crate) proof fn lemma_refw_body_flags(is: Seq<Insn>, p: Program<u8>, l: BtLay, k: int, q: int)
    requires
        super::btemit::flags::bctx(is, l),
        0 <= k < p.insts@.len(),
        refw_ok(p, l, k),
        0 <= q,
        at_code(is, q, refw_body(p, l, k, q)),
        super::emit::flags::lab(is, q + refw_body(p, l, k, q).len()),
    ensures
        super::op::aflags_in(is, q, q + refw_body(p, l, k, q).len()),
        super::emit::flags::lab(is, q),
{
    reveal(refw_core);
    let inst = p.insts@[k];
    let g = inst->BackrefWide_group as int;
    let first = inst->BackrefWide_first as int;
    let count = inst->BackrefWide_count as int;
    let ks0 = refw_ks(p.literals@, first, count);
    assert(refw_tab(p.literals@, first, count, ks0));
    let tk = tk_of(p, k);
    let ks = tk_keys(ks0, tk);
    lemma_refw_tab(ks0, tk);
    let kes = refw_kes(ks);
    let cls = refw_cls(ks, tk);
    let unset = super::btsim::unset_ok(p);
    let u = if unset {
        4int
    } else {
        0int
    };
    let lp = q + 6 + u;
    let end = q + refw_len(unset, tk, kes, cls);
    lemma_refw_kes(ks, tk);
    lemma_refw_insns_len(q, l, g, unset, tk, ks);
    lemma_keys_len(kes, cls, 0);
    assert(refw_body(p, l, k, q) == refw_insns(q, l, g, unset, tk, kes, cls));
    assert(end == refw_end(lp, tk, kes, cls));
    assert(super::btenc::MAX_WORDS < 0x4_0000);
    let hd_ = refw_hd(q, l, g, unset, end);
    let lpi = refw_loop_insns(lp, l, tk, kes, cls);
    assert(refw_insns(q, l, g, unset, tk, kes, cls) == hd_ + lpi);
    lemma_at_code_split(is, q, hd_, lpi);
    lemma_keys_ge(kes, cls, kes.len() as int);
    lemma_refw_hd_flags(is, q, l, g, unset, end);
    lemma_refw_flags(is, lp, l, tk, kes, cls);
    super::emit::flags::lemma_in_cat(is, q, lp, end);
}

/// BT-ref-iU's head of a `BackrefWide`'s template at `q` (`refw_insns`'
/// words before the loop): the slots' loads, an unset group to `end`
/// under `PCRE2_MATCH_UNSET_BACKREF`, the span inside the window.
pub(crate) open spec fn refw_hd(q: int, l: BtLay, g: int, unset: bool, end: int) -> Seq<Insn> {
    let sb = (super::btenc::V0 + 2 * g) as u32;
    let u = if unset {
        4int
    } else {
        0int
    };
    seq![Insn::LdrBlk { t: 15, k: sb }, Insn::LdrBlk { t: 14, k: (sb + 1) as u32 }] + (if unset {
        seq![
            Insn::AddImm { d: 11, n: 15, imm: 1 },
            super::btsim::cbx(q + 3, 11, false, end),
            Insn::AddImm { d: 11, n: 14, imm: 1 },
            super::btsim::cbx(q + 5, 11, false, end),
        ]
    } else {
        seq![]
    }) + seq![
        Insn::CmpReg { n: 14, m: 1 },
        bc(q + 3 + u, Cond::Hi, l.back),
        Insn::CmpReg { n: 15, m: 14 },
        bc(q + 5 + u, Cond::Hi, l.back),
    ]
}

/// [`refw_hd`] at `q` keeps the flags rule and starts with a word a
/// branch may land on ([`lemma_refw_body_flags`]'s first part, on a
/// prover of its own).
#[verifier::spinoff_prover]
proof fn lemma_refw_hd_flags(is: Seq<Insn>, q: int, l: BtLay, g: int, unset: bool, end: int)
    requires
        0 <= q,
        q + 10 < end < 0x4_0000,
        0 <= l.back < 0x4_0000,
        at_code(is, q, refw_hd(q, l, g, unset, end)),
        super::emit::flags::lab(is, end),
        super::emit::flags::lab(is, l.back),
    ensures
        refw_hd(q, l, g, unset, end).len() == 6 + (if unset {
            4int
        } else {
            0int
        }),
        super::op::aflags_in(
            is,
            q,
            q + 6 + (if unset {
                4int
            } else {
                0int
            }),
        ),
        super::emit::flags::lab(is, q),
{
    let u = if unset {
        4int
    } else {
        0int
    };
    let hd_ = refw_hd(q, l, g, unset, end);
    assert(hd_.len() == 6 + u);
    lemma_br(q + 3, end);
    lemma_br(q + 5, end);
    lemma_br(q + 3 + u, l.back);
    lemma_br(q + 5 + u, l.back);
    assert forall|x: int| 0 <= x < 6 + u implies #[trigger] super::op::aflag_at(is, q + x) by {
        lemma_part_flags(is, q, hd_, x);
    }
    assert forall|pc: int| q <= pc < q + 6 + u implies #[trigger] super::op::aflag_at(is, pc) by {
        assert(super::op::aflag_at(is, q + (pc - q)));
    }
    assert(super::emit::flags::lab(is, q)) by {
        lemma_at(is, q, hd_, 0);
    }
}

/// [`refw_ok`], computed (`btsim::inst_ok` of the `BackrefWide` at `k`).
pub(crate) fn refw_inst_ok_x(p: &Program<u8>, l: &BtLayout, k: usize) -> (r: bool)
    requires
        l.sized(*p),
        k < p.insts@.len(),
        p.insts@[k as int] is BackrefWide,
    ensures
        r == super::btsim::inst_ok(*p, l.lay(), k as int),
{
    proof {
        reveal(super::btsim::inst_ok);
        reveal(refw_core);
    }
    let ghost lay = l.lay();
    let site = l.site[k];
    assert(lay.site[k as int] == if site == u32::MAX { -1int } else { site as int });
    match p.insts[k] {
        Inst::BackrefWide { group, first, count, .. } => {
            if group > p.captures || site != u32::MAX || !l.bail || !refu_ascii_t_x(p)
                || !super::btvalidate::fold_ok_x(p, l) {
                return false;
            }
            let w = match refw_table_x(&p.literals, first, count, tk_of_x(p, k)) {
                Some(w) => w,
                None => {
                    return false;
                },
            };
            proof {
                lemma_wtable_kes(&w);
            }
            keys_len_x(&w, REFW_KEYS_MAX).is_some()
        },
        _ => false,
    }
}

/// A table's encodings are [`refw_kes`] and [`refw_cls`] of its keys.
proof fn lemma_wtable_kes(w: &WTable)
    requires
        wtable_ok(*w),
    ensures
        vv(w.kenc@) == refw_kes(w.keys@),
        vvv(w.cenc@) == refw_cls(w.keys@, w.tk),
{
    assert(vv(w.kenc@) =~= refw_kes(w.keys@)) by {
        assert forall|i: int| 0 <= i < w.keys@.len() implies vv(w.kenc@)[i] == refw_kes(w.keys@)[i] by {
            lemma_wtable_cls(w, i);
        }
    }
    assert(vvv(w.cenc@) =~= refw_cls(w.keys@, w.tk)) by {
        assert forall|i: int| 0 <= i < w.keys@.len() implies vvv(w.cenc@)[i] == refw_cls(w.keys@, w.tk)[i] by {
            lemma_wtable_cls(w, i);
        }
    }
}

/// `btvalidate::tmpl_len` of the `BackrefWide` at `k` (layer 1 takes it):
/// its charge, then its words ([`refw_blen`]).
pub(crate) fn refw_tmpl_len_x(p: &Program<u8>, l: &BtLayout, k: usize) -> (r: usize)
    requires
        l.sized(*p),
        k < p.insts@.len(),
        p.insts@[k as int] is BackrefWide,
        super::btsim::inst_ok(*p, l.lay(), k as int),
    ensures
        r as int == super::btvalidate::tmpl_len(*p, l.lay(), k as int),
        r <= 0x10000,
{
    proof {
        reveal(super::btsim::inst_ok);
        reveal(refw_core);
    }
    let ghost lay = l.lay();
    assert(lay.chg[k as int] == l.chg@[k as int] as int);
    let c: usize = if l.chg[k] > 0 {
        2
    } else {
        0
    };
    match p.insts[k] {
        Inst::BackrefWide { first, count, .. } => {
            let tk = tk_of_x(p, k);
            let w = match refw_table_x(&p.literals, first, count, tk) {
                Some(w) => w,
                None => {
                    return 0;
                },
            };
            proof {
                lemma_wtable_kes(&w);
            }
            let kl = match keys_len_x(&w, REFW_KEYS_MAX) {
                Some(x) => x,
                None => {
                    return 0;
                },
            };
            let u: usize = if p.compile_options & crate::options::MATCH_UNSET_BACKREF != 0 {
                10
            } else {
                6
            };
            let o: usize = if tk {
                4
            } else {
                0
            };
            c + u + 33 + o + kl
        },
        _ => 0,
    }
}

/// Appends the body of the `BackrefWide` at `k` at `q` to `out`
/// (`btvalidate::tmpl_b`'s arm), stated as `body_insns`. On a prover of
/// its own: the Turkish words' offsets (BT-ref-tk) took the module's
/// shared query past its rlimit.
#[verifier::spinoff_prover]
pub(crate) fn refw_body_b(out: &mut Ops, p: &Program<u8>, l: &BtLayout, k: usize, q: usize)
    requires
        l.sized(*p),
        k < p.insts@.len(),
        p.insts@[k as int] is BackrefWide,
        super::btsim::inst_ok(*p, l.lay(), k as int),
        p.captures <= super::btenc::MAX_CAPS,
        q < 0x0800_0010,
        old(out).low(),
    ensures
        final(out).low(),
        final(out)@ == old(out)@ + super::btsim::body_insns(*p, l.lay(), k as int, q as int),
{
    // The body is `lemma_body_refw_eq`'s; `body_insns`' other arms open
    // took this query to 57% of its rlimit beside BT-narrow's arm.
    hide(super::btsim::body_insns);
    proof {
        // `inst_ok`'s arm (left closed here, so BT-propw's `pw_ok` no
        // longer needs hiding), the table and the body as `refw_insns`,
        // on a prover of their own (rlimit headroom, #2321).
        lemma_refw_body_x(*p, l.lay(), k as int, q as int);
    }
    let ghost start = old(out)@;
    let ghost lay = l.lay();
    match p.insts[k] {
        Inst::BackrefWide { group, first, count, .. } => {
            let tk = tk_of_x(p, k);
            let w = match refw_table_x(&p.literals, first, count, tk) {
                Some(w) => w,
                None => {
                    return;
                },
            };
            proof {
                lemma_wtable_kes(&w);
            }
            let kl = match keys_len_x(&w, REFW_KEYS_MAX) {
                Some(x) => x,
                None => {
                    return;
                },
            };
            let ghost ks = w.keys@;
            let unset = p.compile_options & crate::options::MATCH_UNSET_BACKREF != 0;
            assert(unset == super::btsim::unset_ok(*p));
            let u: usize = if unset {
                4
            } else {
                0
            };
            let o: usize = if tk {
                4
            } else {
                0
            };
            let lp = q + 6 + u;
            let end = lp + 33 + o + kl;
            refw_hd_b(out, q, l, group, unset, end);
            let ghost mid = out@;
            refw_loop_b(out, lp, l, &w, kl);
            proof {
                lemma_keys_len(refw_kes(ks), refw_cls(ks, tk), 0);
                assert(end as int == q + refw_len(unset, tk, refw_kes(ks), refw_cls(ks, tk)));
                lemma_refw_insns_hd(q as int, lay, group as int, unset, tk, refw_kes(ks), refw_cls(ks, tk));
                assert(out@ == mid + refw_loop_insns(lp as int, lay, tk, refw_kes(ks), refw_cls(ks, tk)));
                assert(mid == start + refw_hd(q as int, lay, group as int, unset, end as int));
            }
            assert(out@ =~= start + refw_insns(
                q as int,
                lay,
                group as int,
                unset,
                tk,
                refw_kes(ks),
                refw_cls(ks, tk),
            ));
        },
        _ => {},
    }
}

/// What [`refw_body_b`] reads of `btsim::inst_ok`'s arm for the
/// `BackrefWide` at `k`: the bail, its table is one, its encodings fit, its group
/// is in range, and its body at `q` is [`refw_insns`] over its keys.
#[verifier::spinoff_prover]
proof fn lemma_refw_body_x(p: Program<u8>, l: BtLay, k: int, q: int)
    requires
        0 <= k < p.insts@.len(),
        p.insts@[k] is BackrefWide,
        super::btsim::inst_ok(p, l, k),
        p.captures <= super::btenc::MAX_CAPS,
    ensures
        ({
            let inst = p.insts@[k];
            let first = inst->BackrefWide_first as int;
            let count = inst->BackrefWide_count as int;
            let ks0 = refw_ks(p.literals@, first, count);
            let tk = tk_of(p, k);
            let kt = tk_keys(ks0, tk);
            &&& l.bail
            &&& refw_tab(p.literals@, first, count, ks0)
            &&& forall|i: int| 0 <= i < kt.len() ==> tri_len(#[trigger] refw_cls(kt, tk)[i], 0) <= REFW_CAP
            &&& keys_len(refw_kes(kt), refw_cls(kt, tk), 0) <= REFW_KEYS_MAX
            &&& inst->BackrefWide_group <= super::btenc::MAX_CAPS
            &&& super::btsim::body_insns(p, l, k, q) == refw_insns(
                q,
                l,
                inst->BackrefWide_group as int,
                super::btsim::unset_ok(p),
                tk,
                refw_kes(kt),
                refw_cls(kt, tk),
            )
        }),
{
    reveal(super::btsim::inst_ok);
    reveal(refw_core);
    lemma_body_refw_eq(p, l, k, q);
}

/// Appends BT-ref-iU's head of a `BackrefWide`'s template at `q`
/// ([`refw_hd`]) to `out`: [`refw_body_b`]'s first words, apart for its
/// headroom.
fn refw_hd_b(out: &mut Ops, q: usize, l: &BtLayout, group: u32, unset: bool, end: usize)
    requires
        group <= super::btenc::MAX_CAPS,
        q < 0x0800_0010,
        q + 10 < end < 0x4000_0000,
        l.back < 0x4000_0000,
        old(out).low(),
    ensures
        final(out).low(),
        final(out)@ == old(out)@ + refw_hd(q as int, l.lay(), group as int, unset, end as int),
{
    let ghost start = old(out)@;
    let u: usize = if unset {
        4
    } else {
        0
    };
    let sb = super::btenc::V0 + 2 * group;
    out.push(Op::LoadBlk { t: 15, k: sb });
    out.push(Op::LoadBlk { t: 14, k: sb + 1 });
    if unset {
        out.push(Op::AddImm { d: 11, n: 15, imm: 1 });
        out.push(super::btvalidate::cbx_x(q + 3, 11, false, end));
        out.push(Op::AddImm { d: 11, n: 14, imm: 1 });
        out.push(super::btvalidate::cbx_x(q + 5, 11, false, end));
    }
    out.push(Op::CmpReg { n: 14, m: 1 });
    out.push(bc_x(q + 3 + u, Cond::Hi, l.back));
    out.push(Op::CmpReg { n: 15, m: 14 });
    out.push(bc_x(q + 5 + u, Cond::Hi, l.back));
    assert(out@ =~= start + refw_hd(q as int, l.lay(), group as int, unset, end as int));
}

/// [`refw_insns`] is [`refw_hd`] then the wide loop.
proof fn lemma_refw_insns_hd(
    q: int,
    l: BtLay,
    g: int,
    unset: bool,
    tk: bool,
    kes: Seq<Seq<u8>>,
    cls: Seq<Seq<Seq<u8>>>,
)
    ensures
        refw_insns(q, l, g, unset, tk, kes, cls) == refw_hd(q, l, g, unset, q + refw_len(unset, tk, kes, cls))
            + refw_loop_insns(
            q + 6 + (if unset {
                4int
            } else {
                0int
            }),
            l,
            tk,
            kes,
            cls,
        ),
{
}

/// One scalar per encoding (`spec_lalt::lemma_enc_read`).
pub(crate) proof fn lemma_enc_inj(a: u32, b: u32)
    requires
        is_scalar(a),
        is_scalar(b),
        encode_scalar(a) == encode_scalar(b),
    ensures
        a == b,
{
    let s = encode_scalar(a);
    assert(literal_spec(s, 0, encode_scalar(a))) by {
        reveal(literal_spec);
        assert(s.subrange(0, s.len() as int) =~= s);
    }
    lemma_enc_read(s, 0, a);
    lemma_enc_read(s, 0, b);
}

/// The scalar a UTF-8 encoding of two to four units would hold
/// ([`dec_guess`]); the caller checks it by encoding it again
/// ([`refw_table_x`]).
fn dec_guess_x(v: &Vec<u8>) -> (r: u32)
    ensures
        r == dec_guess(v@),
{
    let n = v.len();
    if n == 2 {
        (((v[0] & 0x1F) as u32) << 6) | ((v[1] & 0x3F) as u32)
    } else if n == 3 {
        (((v[0] & 0x0F) as u32) << 12) | (((v[1] & 0x3F) as u32) << 6) | ((v[2] & 0x3F) as u32)
    } else if n == 4 {
        (((v[0] & 0x07) as u32) << 18) | (((v[1] & 0x3F) as u32) << 12) | (((v[2] & 0x3F) as u32) << 6) | ((v[3]
            & 0x3F) as u32)
    } else {
        0
    }
}

/// The compare's table of a `BackrefWide` over literals
/// `first..first + count` of `lits`: `None` unless each is a key's
/// encoding ([`refw_tab`]); else the keys' table, its keys [`refw_ks`]'s.
/// For `btvalidate`'s arm (BT-refu-wide).
pub(crate) fn refw_table_x(lits: &Vec<Vec<u8>>, first: u32, count: u32, tk: bool) -> (r: Option<WTable>)
    ensures
        r is Some <==> refw_tab(lits@, first as int, count as int, refw_ks(lits@, first as int, count as int)),
        r matches Some(w) ==> wtable_ok(w) && w.tk == tk && w.keys@ == tk_keys(
            refw_ks(lits@, first as int, count as int),
            tk,
        ),
{
    let ghost ks0 = refw_ks(lits@, first as int, count as int);
    let f = first as usize;
    let n = count as usize;
    let len = lits.len();
    if f > len || n > len - f {
        return None;
    }
    let mut keys: Vec<u32> = Vec::new();
    let mut m: usize = 0;
    while m < n
        invariant
            len == lits@.len(),
            f + n <= len,
            f == first as int,
            n == count as int,
            m <= n,
            keys@.len() == m,
            forall|i: int| 0 <= i < m ==> wkey(#[trigger] keys@[i]),
            forall|i: int| 0 <= i < m ==> (#[trigger] lits@[f + i])@ == encode_scalar(keys@[i]),
            ks0 == refw_ks(lits@, first as int, count as int),
            ks0.len() == n,
            forall|i: int| 0 <= i < m ==> #[trigger] keys@[i] == ks0[i],
        decreases n - m,
    {
        let v = &lits[f + m];
        let d = dec_guess_x(v);
        assert(ks0[m as int] == d);
        if !wkey_x(d) {
            return None;
        }
        let e = super::btwide::enc_x(d);
        if e.len() != v.len() || !lit_at_x(e.as_slice(), 0, v) {
            proof {
                reveal(literal_spec);
                if e@ == v@ {
                    assert(e@.subrange(0, v@.len() as int) =~= v@);
                }
                assert(lits@[f + m as int]@ != encode_scalar(ks0[m as int]));
            }
            return None;
        }
        proof {
            reveal(literal_spec);
            assert(e@ =~= v@);
        }
        keys.push(d);
        m += 1;
    }
    let ghost ks = keys@;
    assert(ks =~= ks0);
    proof {
        assert(refw_tab(lits@, first as int, count as int, ks));
        lemma_refw_tab(ks, tk);
    }
    let kt = tk_keys_x(keys, tk);
    let w = wtable_x(kt, tk);
    Some(w)
}

/// [`tk_keys`] as a value: under Turkish casing `I` and `i`, then `ks`.
pub(crate) fn tk_keys_x(ks: Vec<u32>, tk: bool) -> (r: Vec<u32>)
    ensures
        r@ == tk_keys(ks@, tk),
{
    if !tk {
        return ks;
    }
    let mut r: Vec<u32> = Vec::new();
    r.push(0x49);
    r.push(0x69);
    let mut i: usize = 0;
    while i < ks.len()
        invariant
            i <= ks@.len(),
            r@ == seq![0x49u32, 0x69u32] + ks@.subrange(0, i as int),
        decreases ks@.len() - i,
    {
        r.push(ks[i]);
        i += 1;
        proof {
            assert(r@ =~= seq![0x49u32, 0x69u32] + ks@.subrange(0, i as int));
        }
    }
    assert(ks@.subrange(0, ks@.len() as int) =~= ks@);
    r
}

/// [`tk_of`] as a value.
pub(crate) fn tk_of_x(p: &Program<u8>, k: usize) -> (r: bool)
    requires
        k < p.insts@.len(),
    ensures
        r == tk_of(*p, k as int),
{
    match p.insts[k] {
        Inst::BackrefWide { extra, .. } => extra & crate::options::EXTRA_CASELESS_RESTRICT == 0 && extra
            & crate::options::EXTRA_TURKISH_CASING != 0,
        _ => false,
    }
}

/// [`super::btutf::refu_ascii_t`] as a value: no UCP, and the tables'
/// lower case of each unit below 0x80 ASCII's.
pub(crate) fn refu_ascii_t_x(p: &Program<u8>) -> (r: bool)
    ensures
        r == super::btutf::refu_ascii_t(*p),
{
    if p.ucp {
        return false;
    }
    let mut u: u8 = 0;
    while u < 0x80
        invariant
            u <= 0x80,
            forall|j: int|
                0 <= j < u ==> #[trigger] p.tables@[crate::tables::LCC_OFFSET + j] as int
                    == super::btutf::ascii_lower(j),
        decreases 0x80 - u,
    {
        let want = match u {
            0x41..=0x5a => u + 0x20,
            _ => u,
        };
        if p.tables.lower(u) != want {
            return false;
        }
        u += 1;
    }
    true
}
} // verus!

#[cfg(test)]
mod tests {
    use super::{WTable, refw_keys_x, refw_walk_x, tk_keys_x, wclass_x, wkey_x, wtable_x};
    use crate::options::{CASELESS, CompileOptions, MatchOptions, UTF};
    use crate::regex::{MatchState, MatchStatus, Regex};
    use vstd::prelude::*;

    fn ascii_lcc() -> Vec<u8> {
        (0..=255u8).map(|u| u.to_ascii_lowercase()).collect()
    }

    // Inside `verus!` so the ghost tables are passed as `Ghost(..)` (the lower-case
    // map at `LCC_OFFSET`, as `refw_walk_x` asks), not minted with `assume_new`,
    // which ci/lint-unsafe.sh allows only in a token seam.
    verus! {

    /// `refw_walk_x` over `lcc` as the tables' lower-case map.
    fn walk(lcc: &[u8], w: &WTable, s: &[u8], pos: usize, b: usize, e: usize) -> Option<Option<usize>> {
        refw_walk_x(
            lcc, w, s, s, pos, b, e,
            Ghost(Seq::new((crate::tables::LCC_OFFSET + 256) as nat, |i: int| if i >= crate::tables::LCC_OFFSET { lcc@[i - crate::tables::LCC_OFFSET] } else { 0u8 })),
        )
    }

    } // verus!

    /// `wclass_x` matches the unicode crate's caseless compare: each member
    /// folds as the key does.
    #[test]
    fn wclass_is_the_caseless_class() {
        for (d, want) in [
            (0x3a3u32, &[0x3a3u32, 0x3c3, 0x3c2][..]),
            (0xb5, &[0xb5, 0x39c, 0x3bc][..]),
            (0x23a, &[0x23a, 0x2c65][..]),
            (0x10a, &[0x10a, 0x10b][..]),
        ] {
            let mut got = wclass_x(d);
            got.sort_unstable();
            got.dedup();
            let mut want = want.to_vec();
            want.sort_unstable();
            assert_eq!(got, want, "U+{d:04X}");
            assert!(wkey_x(d), "U+{d:04X}");
        }
        // Classes holding an ASCII member are no keys: U+212A (K), U+017F (s).
        assert!(!wkey_x(0x212a));
        assert!(!wkey_x(0x17f));
        assert!(!wkey_x(0x41));
    }

    /// The compare answers as the VM's caseless backreference where it does
    /// not bail: `(?i)^(G)\1` in UTF mode over `G` followed by each tail.
    #[test]
    fn refw_walk_answers_as_the_vm() {
        let lcc = ascii_lcc();
        let groups = [
            "\u{3a3}\u{386}\u{39c}\u{39f}\u{3a3}",
            "\u{3c3}\u{3ac}\u{3bc}\u{3bf}\u{3c2}",
            "\u{b5}",
            "\u{23a}\u{23a}\u{23a}",
            "\u{2c65}\u{2c65}",
            "\u{10a}",
            "a\u{23a}b",
            "k\u{e9}",
            "\u{e9}s",
            "\u{fc}x",
        ];
        let tails = [
            "\u{3c3}\u{3ac}\u{3bc}\u{3bf}\u{3c2}",
            "\u{3a3}\u{386}\u{39c}\u{39f}\u{3a3}",
            "\u{3c3}\u{3ac}\u{3bc}\u{3bf}\u{3c3}",
            "\u{3c3}\u{3ac}\u{3bc}\u{3bf}",
            "\u{39c}",
            "\u{3bc}",
            "\u{b5}",
            "\u{2c65}\u{2c65}\u{2c65}",
            "\u{23a}\u{2c65}\u{23a}",
            "\u{23a}\u{23a}",
            "\u{2c65}\u{2c65}x",
            "\u{10b}",
            "\u{10a}",
            "A\u{2c65}B",
            "a\u{23a}",
            "K\u{c9}",
            "\u{212a}\u{e9}",
            "\u{c9}S",
            "\u{c9}\u{17f}",
            "\u{dc}X",
            "",
            "\u{e9}",
            "x",
        ];
        let (mut answered, mut bailed, mut matched) = (0, 0, 0);
        for g in groups {
            let pat = format!("^({g})\\1");
            let re = Regex::new_tiered_up(
                pat.as_bytes(),
                &CompileOptions::with_options(UTF | CASELESS),
            )
            .unwrap();
            let p = re.program().vm().unwrap().as_program();
            let keys = refw_keys_x(p, 64);
            let w: WTable = wtable_x(keys, false);
            for tail in tails {
                let mut subj = g.as_bytes().to_vec();
                subj.extend_from_slice(tail.as_bytes());
                let mut bytes: Vec<Vec<u8>> = vec![subj.clone()];
                // And malformed tails: a lead byte alone, a cut encoding.
                let mut cut = subj.clone();
                cut.truncate(subj.len().saturating_sub(1));
                bytes.push(cut);
                let mut lone = g.as_bytes().to_vec();
                lone.push(0xc8);
                bytes.push(lone);
                for s in bytes {
                    let gl = g.len();
                    let got = walk(&lcc, &w, &s, gl, 0, gl);
                    let mut opts = MatchOptions::with_options(crate::options::NO_UTF_CHECK);
                    opts.limits.match_limit = 1_000_000;
                    let mut st = MatchState::new();
                    let mut ov = vec![usize::MAX; 4];
                    let o = re.match_at(&s, 0, &opts, &mut st, &mut ov).unwrap();
                    let vm = match o.status {
                        MatchStatus::Matched => Some(ov[1]),
                        MatchStatus::NoMatch => None,
                        other => panic!("{pat} on {s:x?}: {other:?}"),
                    };
                    match got {
                        None => bailed += 1,
                        Some(x) => {
                            assert_eq!(x, vm, "{pat} on {s:x?}");
                            answered += 1;
                            if x.is_some() {
                                matched += 1;
                            }
                        }
                    }
                }
            }
        }
        assert!(
            answered > 400 && matched >= 20,
            "{answered} {matched} {bailed}"
        );
        eprintln!("refw_walk: {answered} answered ({matched} matched), {bailed} bailed");
    }

    /// BT-ref-tk (#2095): the Turkish compare (`I` and `i` first among the
    /// keys, `kclass`'s Turkish classes) answers as the VM's caseless
    /// backreference under Turkish casing where it does not bail:
    /// `(*TURKISH_CASING)^(G)\1` in UTF mode over `G` followed by each
    /// tail, malformed tails too; a group of `I`s and `i`s never bails.
    #[test]
    fn refw_walk_tk_answers_as_the_vm() {
        let lcc = ascii_lcc();
        let groups = [
            "i",
            "I",
            "Ii",
            "\u{130}",
            "\u{131}",
            "\u{130}\u{131}",
            "ki",
            "I\u{e9}",
            "\u{e9}i\u{130}",
        ];
        let tails = [
            "i",
            "I",
            "\u{130}",
            "\u{131}",
            "Ii",
            "\u{131}\u{130}",
            "\u{131}i",
            "I\u{130}",
            "\u{130}\u{131}",
            "iI",
            "ki",
            "K\u{131}",
            "I\u{c9}",
            "\u{131}\u{e9}",
            "\u{c9}i\u{130}",
            "\u{e9}\u{130}i",
            "x",
            "",
        ];
        let (mut answered, mut bailed, mut matched) = (0, 0, 0);
        for g in groups {
            let pat = format!("(*TURKISH_CASING)^({g})\\1");
            let re = Regex::new_tiered_up(
                pat.as_bytes(),
                &CompileOptions::with_options(UTF | CASELESS),
            )
            .unwrap();
            let p = re.program().vm().unwrap().as_program();
            let w: WTable = wtable_x(tk_keys_x(refw_keys_x(p, 64), true), true);
            let ascii = g.bytes().all(|b| b == b'i' || b == b'I');
            for tail in tails {
                let mut subj = g.as_bytes().to_vec();
                subj.extend_from_slice(tail.as_bytes());
                let mut bytes: Vec<Vec<u8>> = vec![subj.clone()];
                let mut cut = subj.clone();
                cut.truncate(subj.len().saturating_sub(1));
                bytes.push(cut);
                let mut lone = g.as_bytes().to_vec();
                lone.push(0xc4);
                bytes.push(lone);
                for s in bytes {
                    let gl = g.len();
                    let got = walk(&lcc, &w, &s, gl, 0, gl);
                    let mut opts = MatchOptions::with_options(crate::options::NO_UTF_CHECK);
                    opts.limits.match_limit = 1_000_000;
                    let mut st = MatchState::new();
                    let mut ov = vec![usize::MAX; 4];
                    let o = re.match_at(&s, 0, &opts, &mut st, &mut ov).unwrap();
                    let vm = match o.status {
                        MatchStatus::Matched => Some(ov[1]),
                        MatchStatus::NoMatch => None,
                        other => panic!("{pat} on {s:x?}: {other:?}"),
                    };
                    match got {
                        None => {
                            assert!(!ascii, "{pat} on {s:x?}: bailed");
                            bailed += 1;
                        }
                        Some(x) => {
                            assert_eq!(x, vm, "{pat} on {s:x?}");
                            answered += 1;
                            if x.is_some() {
                                matched += 1;
                            }
                        }
                    }
                }
            }
        }
        assert!(
            answered > 300 && matched >= 20,
            "{answered} {matched} {bailed}"
        );
        eprintln!("refw_walk (Turkish): {answered} answered ({matched} matched), {bailed} bailed");
    }

    /// The census programs' tables fit: every key's trie and all the keys
    /// are within the builder's caps (`keys_len_x`).
    #[test]
    fn census_tables_fit() {
        for pat in [
            "(\u{3a3}\u{386}\u{39c}\u{39f}\u{3a3}) \\1",
            "(\u{3c3}\u{3ac}\u{3bc}\u{3bf}\u{3c2}) \\1",
            "^(\u{b5})\\1{2}$",
            "(\u{10a})\\1",
            "^(\u{23a})\\1*(.)",
            "(\u{23a}\u{23a}\u{23a})?\\1",
            "(\u{2c65}\u{2c65})\\1",
        ] {
            let re = Regex::new_tiered_up(
                pat.as_bytes(),
                &CompileOptions::with_options(UTF | CASELESS),
            )
            .unwrap();
            let p = re.program().vm().unwrap().as_program();
            let keys = refw_keys_x(p, 64);
            assert!(!keys.is_empty(), "{pat}");
            let w = wtable_x(keys, false);
            let kl = super::keys_len_x(&w, 0x10_0000).unwrap_or_else(|| panic!("{pat}"));
            assert!(kl < 0x1_0000, "{pat}: {kl}");
            eprintln!("{pat}: {} keys, {kl} words", w.keys.len());
        }
    }

    /// The template's words, as the builder emits them (`refw_loop_b`),
    /// decoded and run in the aarch64 model (`scalar::step_x`) from the
    /// loop's head, answer as `refw_walk_x` (and so, where they do not
    /// bail, as the VM): the template's end with the position, the
    /// backtrack routine, or the bail exit.
    #[test]
    fn refw_words_answer_as_the_compare() {
        use super::super::btvalidate::BtLayout;
        use super::super::check::{Insn, decode_bt};
        use super::super::op::Ops;
        use super::super::scalar::step_x;
        let lcc = ascii_lcc();
        let groups = [
            "\u{3a3}\u{386}\u{39c}\u{39f}\u{3a3}",
            "\u{b5}",
            "\u{23a}\u{23a}",
            "\u{2c65}",
            "\u{10a}",
            "a\u{23a}b",
            "k\u{e9}",
            "\u{fc}x",
            // BT-ref-tk: `I`, `i`, U+0130 and U+0131's Turkish classes.
            "i",
            "I\u{e9}",
            "\u{130}",
            "\u{131}k",
        ];
        let tails = [
            "\u{3c3}\u{3ac}\u{3bc}\u{3bf}\u{3c2}",
            "\u{3c3}\u{3ac}\u{3bc}\u{3bf}\u{3c3}",
            "\u{39c}",
            "\u{3bc}",
            "\u{2c65}\u{2c65}",
            "\u{23a}\u{2c65}",
            "\u{2c65}",
            "\u{10b}",
            "A\u{2c65}B",
            "K\u{c9}",
            "\u{212a}\u{e9}",
            "\u{dc}X",
            "",
            "x",
            "i",
            "I\u{c9}",
            "\u{130}",
            "\u{131}K",
            "\u{131}\u{e9}",
        ];
        let (mut runs, mut ends, mut backs, mut bails) = (0, 0, 0, 0);
        for (g, tk) in groups.iter().flat_map(|g| [(*g, false), (*g, true)]) {
            let pat = if tk {
                format!("(*TURKISH_CASING)^({g})\\1")
            } else {
                format!("^({g})\\1")
            };
            let re = Regex::new_tiered_up(
                pat.as_bytes(),
                &CompileOptions::with_options(UTF | CASELESS),
            )
            .unwrap();
            let p = re.program().vm().unwrap().as_program();
            let w: WTable = wtable_x(tk_keys_x(refw_keys_x(p, 64), tk), tk);
            let kl = super::keys_len_x(&w, 0x10_0000).unwrap();
            let lp = 100usize;
            let o = if tk { 4 } else { 0 };
            let end = lp + 33 + o + kl;
            let back = end + 10;
            let l = BtLayout {
                heads: vec![],
                back,
                res: vec![],
                site: vec![],
                sitek: vec![],
                dw: vec![],
                ins: vec![],
                cls: vec![],
                ncl: 1,
                nslots: 0,
                nregs: 0,
                fb: 0,
                ub: 0,
                data: vec![],
                chg: vec![],
                pre: vec![],
                skip: vec![],
                bail: true,
                vec: false,
                vlo: 0,
                vspan: 0,
                vec2: false,
                vlo2: 0,
                vspan2: 0,
                m0: 0,
                l0: 0,
                c0: 0,
                e0: 0,
                ctx: vec![],
                verbs: false,
                fold: lcc.clone(),
                napl: false,
                mark: false,
                scs: false,
                rec: false,
            };
            let mut out = Ops::new();
            super::refw_loop_b(&mut out, lp, &l, &w, kl);
            let ws = out.words();
            assert_eq!(ws.len(), 33 + o + kl, "{pat}");
            let mut is = vec![Insn::Ret; back + 1];
            for (q, &wd) in ws.iter().enumerate() {
                is[lp + q] = decode_bt(wd).unwrap_or_else(|| panic!("{pat}: word {q} {wd:#x}"));
            }
            for tail in tails {
                let mut s = g.as_bytes().to_vec();
                s.extend_from_slice(tail.as_bytes());
                let gl = g.len();
                for (b, e, pos) in [(0, gl, gl), (0, gl, s.len()), (0, 0, gl)] {
                    let want = walk(&lcc, &w, &s, pos, b, e);
                    let mut x = vec![0u64; 32];
                    x[1] = s.len() as u64;
                    x[2] = pos as u64;
                    x[14] = e as u64;
                    x[15] = b as u64;
                    let (mut fa, mut fb, mut pc) = (0u64, 0u64, i64::try_from(lp).unwrap());
                    let mut steps = 0;
                    let got = loop {
                        let q = usize::try_from(pc).unwrap();
                        if q == end {
                            break Some(Some(x[2] as usize));
                        }
                        if q == back {
                            break Some(None);
                        }
                        if q == 6 {
                            break None;
                        }
                        let i = is[q];
                        let v = match i {
                            Insn::LdrbSubject { m, .. } => u64::from(s[x[m as usize] as usize]),
                            Insn::LdrbTable { t, .. } => {
                                u64::from(lcc[(x[t as usize] - 320) as usize])
                            }
                            _ => 0,
                        };
                        let (y, a, bb, next) = step_x(i, &x, fa, fb, pc, v).unwrap();
                        x = y;
                        fa = a;
                        fb = bb;
                        pc = next;
                        steps += 1;
                        assert!(steps < 100_000, "{pat}");
                    };
                    assert_eq!(got, want, "{pat} on {s:x?} from {pos}, group {b}..{e}");
                    runs += 1;
                    match got {
                        Some(Some(_)) => ends += 1,
                        Some(None) => backs += 1,
                        None => bails += 1,
                    }
                }
            }
        }
        assert!(ends >= 10 && backs >= 50, "{runs} {ends} {backs} {bails}");
        eprintln!("refw words: {runs} runs, {ends} to the end, {backs} back, {bails} bailed");
    }
}
