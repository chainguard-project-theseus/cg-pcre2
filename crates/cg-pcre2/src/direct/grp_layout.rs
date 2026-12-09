//! The code layout of the single-pass grouped direct emit, design A
//! (verus/theorems/DE1.md, item 22): what its code is after each element
//! read, and why inserting a `Split` and moving the code after it keeps
//! it so.
//!
//! The program is `gprog` of the possessed elements read as one outer
//! group (`es`). After the elements before `k`, with `d` groups open,
//! the code is that of [`comp`]: those elements, each open group closed
//! at once by a plain `)`. Read so, every open group's last alternative
//! is its last, and none is optional, which is all the emitter knows
//! yet. Its `|`s' `Jump`s are the holes: their targets are the open
//! groups' `)`s, not read yet.
//!
//! - A piece, an anchor or a `(` puts elements in before the `)`s that
//!   close a scan from before them no differently, so the code before it
//!   stays as it is ([`lemma_scan_ins`]).
//! - An `|` gives the innermost open group's last separator `l` a next
//!   alternative: its `Split` goes in at the end of `l`'s code, and every
//!   target past that point moves one on ([`lemma_bar_code`]).
//! - A `)?` makes the innermost open group optional: its `Split` goes in
//!   at the start of the group's code, and every target past that point
//!   moves one on ([`lemma_opt_code`]).
//! - A plain `)` changes nothing: the elements read so far are the same,
//!   and the group's holes are filled with the code's end.
//!
//! No target in the code before an insertion point is past it, and none
//! after it is at or before it, so moving the code after it and adding
//! one to its targets past the point is the new code.

#[cfg(verus_keep_ghost)]
use crate::compile::gseq::{
    cpos, ecode, esize, galt, gcap, gcl, gclose, gcls, gcode, glits, gnc, gnext, gnl, gnr, gob,
    gop, gopt, lemma_ecode_len, lemma_gcl_ge, lemma_gcode_len, lemma_gnext_ge, lit_start, nxt,
    pchar, run_chars, vm_anc,
};
#[cfg(verus_keep_ghost)]
use crate::compile::subset::tok_code;
#[cfg(verus_keep_ghost)]
use crate::vm::Inst;
#[cfg(verus_keep_ghost)]
use cg_pcre2_syntax::subset::{GTok, Tok, tok_char};
use vstd::prelude::*;

verus! {

// ---- The completion ----

/// `d` plain `)`s.
pub(super) open spec fn closes(d: nat) -> Seq<GTok> {
    Seq::new(d, |_i: int| GTok::Close(false))
}

/// The elements of `es` before `k`, then a plain `)` for each of the `d`
/// groups still open: the pattern whose code the emitter has made after
/// reading them.
pub(super) open spec fn comp(es: Seq<GTok>, k: int, d: nat) -> Seq<GTok> {
    es.subrange(0, k) + closes(d)
}

/// What a scan ([`gnext`], [`gcl`], [`gob`]) reads of an element: `(`,
/// `)`, `|`, or neither.
pub(super) open spec fn kind(e: GTok) -> int {
    match e {
        GTok::Open(_) => 0,
        GTok::Close(_) => 1,
        GTok::Bar => 2,
        _ => 3,
    }
}

/// The depth a scan from element `j`, `d` groups in, is at when it
/// reaches element `p`, if it has not stopped before.
pub(super) open spec fn sdep(es: Seq<GTok>, j: int, d: nat, p: int) -> nat
    decreases p - j,
{
    if j < p && 0 <= j < es.len() {
        match es[j] {
            GTok::Open(_) => sdep(es, j + 1, d + 1, p),
            GTok::Close(_) => if d == 0 {
                0
            } else {
                sdep(es, j + 1, (d - 1) as nat, p)
            },
            _ => sdep(es, j + 1, d, p),
        }
    } else {
        d
    }
}

/// `r`, a scan's stop in a run of elements, in another that has `delta`
/// more elements put in at `k`: where it was before `k` (or at `k`, when
/// `keep`), else `delta` on.
pub(super) open spec fn shift(r: int, k: int, delta: int, keep: bool) -> int {
    if r < k || (keep && r == k) {
        r
    } else {
        r + delta
    }
}

// ---- Scans ----

/// The depth a scan goes on at after element `j`, when it goes on.
pub(super) open spec fn dnext(e: GTok, d: nat) -> nat {
    match e {
        GTok::Open(_) => d + 1,
        GTok::Close(_) => if d == 0 {
            0
        } else {
            (d - 1) as nat
        },
        _ => d,
    }
}

/// One step of the scans from element `j`: past the end they stop at
/// it; a `)` at depth 0 stops both, an `|` at depth 0 stops [`gnext`];
/// any other element goes on at [`dnext`].
pub(super) proof fn lemma_scan_step(es: Seq<GTok>, j: int, d: nat)
    requires
        0 <= j < es.len(),
    ensures
        gnext(es, j, d) == if (es[j] is Close || es[j] is Bar) && d == 0 {
            j
        } else {
            gnext(es, j + 1, dnext(es[j], d))
        },
        gcl(es, j, d) == if es[j] is Close && d == 0 {
            j
        } else {
            gcl(es, j + 1, dnext(es[j], d))
        },
        sdep(es, j, d, j + 1) == dnext(es[j], d),
{
    assert(sdep(es, j + 1, dnext(es[j], d), j + 1) == dnext(es[j], d));
}

/// Two runs of elements alike to the scans from `a`'s `p` and `b`'s `q`
/// on: the scans stop at the same elements, `q - p` apart.
pub(super) proof fn lemma_scan_suffix(a: Seq<GTok>, b: Seq<GTok>, p: int, q: int, d: nat)
    requires
        0 <= p <= a.len(),
        0 <= q,
        b.len() - q == a.len() - p,
        forall|i: int| 0 <= i < a.len() - p ==> kind(#[trigger] a[p + i]) == kind(b[q + i]),
    ensures
        gnext(b, q, d) == gnext(a, p, d) + (q - p),
        gcl(b, q, d) == gcl(a, p, d) + (q - p),
    decreases a.len() - p,
{
    if p < a.len() {
        assert(kind(a[p + 0]) == kind(b[q + 0]));
        assert(a[p + 0] == a[p] && b[q + 0] == b[q]);
        lemma_scan_step(a, p, d);
        lemma_scan_step(b, q, d);
        assert(dnext(a[p], d) == dnext(b[q], d));
        assert forall|i: int| 0 <= i < a.len() - (p + 1) implies kind(#[trigger] a[(p + 1) + i]) == kind(b[(q + 1) + i]) by {
            assert(kind(a[p + (i + 1)]) == kind(b[q + (i + 1)]));
            assert(p + (i + 1) == (p + 1) + i && q + (i + 1) == (q + 1) + i);
        }
        lemma_scan_suffix(a, b, p + 1, q + 1, dnext(a[p], d));
    }
}

/// Two runs of elements alike to the scans from `j` to `k`, and at `k`
/// the scans of `b` stop where `a`'s do [`shift`]ed: from `j` too.
pub(super) proof fn lemma_scan_prefix(
    a: Seq<GTok>,
    b: Seq<GTok>,
    j: int,
    k: int,
    d: nat,
    dn: int,
    keep: bool,
    dc: int,
)
    requires
        0 <= j <= k,
        k <= a.len(),
        k <= b.len(),
        forall|i: int| j <= i < k ==> kind(#[trigger] a[i]) == kind(b[i]),
        forall|dd: nat| #[trigger] gnext(b, k, dd) == shift(gnext(a, k, dd), k, dn, keep),
        forall|dd: nat| #[trigger] gcl(b, k, dd) == shift(gcl(a, k, dd), k, dc, false),
    ensures
        gnext(b, j, d) == shift(gnext(a, j, d), k, dn, keep),
        gcl(b, j, d) == shift(gcl(a, j, d), k, dc, false),
    decreases k - j,
{
    if j < k {
        assert(kind(a[j]) == kind(b[j]));
        lemma_scan_step(a, j, d);
        lemma_scan_step(b, j, d);
        assert(dnext(a[j], d) == dnext(b[j], d));
        lemma_scan_prefix(a, b, j + 1, k, dnext(a[j], d), dn, keep, dc);
    } else {
        assert(gnext(b, k, d) == shift(gnext(a, k, d), k, dn, keep));
        assert(gcl(b, k, d) == shift(gcl(a, k, d), k, dc, false));
    }
}

/// A scan that reaches element `p` goes on from it at the depth it has
/// there ([`sdep`]).
pub(super) proof fn lemma_scan_pass(es: Seq<GTok>, j: int, d: nat, p: int)
    requires
        0 <= j <= p <= es.len(),
    ensures
        gnext(es, j, d) >= p ==> gnext(es, j, d) == gnext(es, p, sdep(es, j, d, p)),
        gcl(es, j, d) >= p ==> gcl(es, j, d) == gcl(es, p, sdep(es, j, d, p)),
    decreases p - j,
{
    if j < p {
        lemma_scan_step(es, j, d);
        if !(es[j] is Close && d == 0) {
            lemma_scan_pass(es, j + 1, dnext(es[j], d), p);
        }
        if es[j] is Close && d == 0 {
            assert(sdep(es, j, d, p) == 0);
        }
    }
}

/// A scan one or more groups in reads past the group it is in: on from
/// that group's `)` at one group less.
pub(super) proof fn lemma_scan_skip(es: Seq<GTok>, j: int, d: nat)
    requires
        0 <= j <= es.len(),
        gcl(es, j, 0) < es.len(),
    ensures
        gnext(es, j, d + 1) == gnext(es, gcl(es, j, 0) + 1, d),
        gcl(es, j, d + 1) == gcl(es, gcl(es, j, 0) + 1, d),
{
    lemma_scan_skip_at(es, j, 0, d);
}

/// [`lemma_scan_skip`] from `e` groups into the group: on from its `)`.
proof fn lemma_scan_skip_at(es: Seq<GTok>, j: int, e: nat, d: nat)
    requires
        0 <= j <= es.len(),
        gcl(es, j, e) < es.len(),
    ensures
        gnext(es, j, e + d + 1) == gnext(es, gcl(es, j, e) + 1, d),
        gcl(es, j, e + d + 1) == gcl(es, gcl(es, j, e) + 1, d),
    decreases es.len() - j,
{
    lemma_gcl_ge(es, j, e);
    assert(j < es.len());
    lemma_scan_step(es, j, e);
    lemma_scan_step(es, j, e + d + 1);
    match es[j] {
        GTok::Open(_) => {
            lemma_scan_skip_at(es, j + 1, e + 1, d);
            assert(e + 1 + d + 1 == (e + d + 1) + 1);
        },
        GTok::Close(_) => {
            if e > 0 {
                lemma_scan_skip_at(es, j + 1, (e - 1) as nat, d);
                assert((e - 1) as nat + d + 1 == ((e + d + 1) - 1) as nat);
            } else {
                assert(gcl(es, j, e) == j);
                lemma_scan_step(es, j, d);
            }
        },
        _ => {
            lemma_scan_skip_at(es, j + 1, e, d);
        },
    }
}

/// A scan that stops at an `|` or `)` from `j` stops no later than one
/// that stops at a `)` alone.
pub(super) proof fn lemma_gnext_le_gcl(es: Seq<GTok>, j: int, d: nat)
    requires
        0 <= j <= es.len(),
    ensures
        gnext(es, j, d) <= gcl(es, j, d),
    decreases es.len() - j,
{
    if j < es.len() {
        lemma_scan_step(es, j, d);
        if !((es[j] is Close || es[j] is Bar) && d == 0) {
            lemma_gnext_le_gcl(es, j + 1, dnext(es[j], d));
        } else {
            lemma_gcl_ge(es, j, d);
        }
    }
}

/// A backward scan ([`gob`]) reads only the elements before `j`.
pub(super) proof fn lemma_gob_prefix(a: Seq<GTok>, b: Seq<GTok>, j: int, d: nat)
    requires
        0 <= j <= a.len(),
        j <= b.len(),
        forall|i: int| 0 <= i < j ==> #[trigger] a[i] == b[i],
    ensures
        gob(a, j, d) == gob(b, j, d),
    decreases j,
{
    if j > 0 {
        assert(a[j - 1] == b[j - 1]);
        match a[j - 1] {
            GTok::Close(_) => lemma_gob_prefix(a, b, j - 1, d + 1),
            GTok::Open(_) => if d > 0 {
                lemma_gob_prefix(a, b, j - 1, (d - 1) as nat);
            },
            _ => lemma_gob_prefix(a, b, j - 1, d),
        }
    }
}

/// The capturing `(`s before element `n` are at most `n`.
pub(super) proof fn lemma_gnr_le(es: Seq<GTok>, n: int)
    requires
        0 <= n,
    ensures
        0 <= gnr(es, n) <= n,
    decreases n,
{
    if n > 0 {
        lemma_gnr_le(es, n - 1);
    }
}

/// A backward scan stops before where it starts.
pub(super) proof fn lemma_gob_lt(es: Seq<GTok>, j: int, d: nat)
    requires
        0 <= j,
    ensures
        gob(es, j, d) < j,
    decreases j,
{
    if 0 < j <= es.len() {
        match es[j - 1] {
            GTok::Close(_) => lemma_gob_lt(es, j - 1, d + 1),
            GTok::Open(_) => if d > 0 {
                lemma_gob_lt(es, j - 1, (d - 1) as nat);
            },
            _ => lemma_gob_lt(es, j - 1, d),
        }
    }
}

// ---- The completion, element by element ----

/// The completion's elements: those read, then the `)`s.
pub(super) proof fn lemma_comp(es: Seq<GTok>, k: int, d: nat)
    requires
        0 <= k <= es.len(),
    ensures
        comp(es, k, d).len() == k + d,
        forall|i: int| 0 <= i < k ==> #[trigger] comp(es, k, d)[i] == es[i],
        forall|i: int| k <= i < k + d ==> #[trigger] comp(es, k, d)[i] == GTok::Close(false),
{
}

/// A plain `)` read at `k` is the completion's first `)` there: the
/// completion after it is the one before it.
pub(super) proof fn lemma_comp_close_eq(es: Seq<GTok>, k: int, d: nat)
    requires
        0 <= k < es.len(),
        d >= 1,
        es[k] == GTok::Close(false),
    ensures
        comp(es, k + 1, (d - 1) as nat) == comp(es, k, d),
{
    lemma_comp(es, k, d);
    lemma_comp(es, k + 1, (d - 1) as nat);
    assert(comp(es, k + 1, (d - 1) as nat) =~= comp(es, k, d));
}

/// The `)`s of the completion after an element that opens or closes no
/// group are those before it, one on, and after a `(` one more: the scans
/// from the code before it read them alike.
proof fn lemma_comp_tail(es: Seq<GTok>, k: int, d: nat, d2: nat, q: int)
    requires
        0 <= k < es.len(),
        d <= d2,
        q == k + 1 + (d2 - d),
    ensures
        ({
            let a = comp(es, k, d);
            let b = comp(es, k + 1, d2);
            &&& b.len() - q == a.len() - k
            &&& forall|i: int| 0 <= i < a.len() - k ==> kind(#[trigger] a[k + i]) == kind(b[q + i])
        }),
{
    lemma_comp(es, k, d);
    lemma_comp(es, k + 1, d2);
}

/// After a piece or an anchor at `k`, the scans from the code before it
/// stop where they did, one on past `k`.
pub(super) proof fn lemma_comp_piece(es: Seq<GTok>, k: int, d: nat, j: int, dd: nat)
    requires
        0 <= j <= k < es.len(),
        d >= 1,
        es[k] is P || es[k] is A,
    ensures
        gnext(comp(es, k + 1, d), j, dd) == shift(gnext(comp(es, k, d), j, dd), k, 1, false),
        gcl(comp(es, k + 1, d), j, dd) == shift(gcl(comp(es, k, d), j, dd), k, 1, false),
{
    let a = comp(es, k, d);
    let b = comp(es, k + 1, d);
    lemma_comp(es, k, d);
    lemma_comp(es, k + 1, d);
    lemma_comp_tail(es, k, d, d, k + 1);
    assert forall|x: nat| #![trigger gnext(b, k, x)] #![trigger gcl(b, k, x)] gnext(b, k, x) == shift(gnext(a, k, x), k, 1, false) && gcl(b, k, x) == shift(
        gcl(a, k, x),
        k,
        1,
        false,
    ) by {
        lemma_scan_step(b, k, x);
        lemma_scan_suffix(a, b, k, k + 1, x);
        lemma_gnext_ge(a, k, x);
        lemma_gcl_ge(a, k, x);
    }
    lemma_scan_prefix(a, b, j, k, dd, 1, false, 1);
}

/// After a `(` at `k`, the scans from the code before it stop where they
/// did, two on past `k` (the `(` and its `)`).
pub(super) proof fn lemma_comp_open(es: Seq<GTok>, k: int, d: nat, j: int, dd: nat)
    requires
        0 <= j <= k < es.len(),
        d >= 1,
        es[k] is Open,
    ensures
        gnext(comp(es, k + 1, d + 1), j, dd) == shift(gnext(comp(es, k, d), j, dd), k, 2, false),
        gcl(comp(es, k + 1, d + 1), j, dd) == shift(gcl(comp(es, k, d), j, dd), k, 2, false),
{
    let a = comp(es, k, d);
    let b = comp(es, k + 1, d + 1);
    lemma_comp(es, k, d);
    lemma_comp(es, k + 1, d + 1);
    lemma_comp_tail(es, k, d, d + 1, k + 2);
    assert forall|x: nat| #![trigger gnext(b, k, x)] #![trigger gcl(b, k, x)] gnext(b, k, x) == shift(gnext(a, k, x), k, 2, false) && gcl(b, k, x) == shift(
        gcl(a, k, x),
        k,
        2,
        false,
    ) by {
        lemma_scan_step(b, k, x);
        lemma_scan_step(b, k + 1, x + 1);
        assert(dnext(b[k + 1], x + 1) == x);
        lemma_scan_suffix(a, b, k, k + 2, x);
        lemma_gnext_ge(a, k, x);
        lemma_gcl_ge(a, k, x);
    }
    lemma_scan_prefix(a, b, j, k, dd, 2, false, 2);
}

/// After an `|` at `k`, the scans from the code before it stop where they
/// did, one on past `k`; but a scan for the next separator that reached
/// the `)` at `k` stops at the `|` there.
pub(super) proof fn lemma_comp_bar(es: Seq<GTok>, k: int, d: nat, j: int, dd: nat)
    requires
        0 <= j <= k < es.len(),
        d >= 1,
        es[k] is Bar,
    ensures
        gnext(comp(es, k + 1, d), j, dd) == shift(gnext(comp(es, k, d), j, dd), k, 1, true),
        gcl(comp(es, k + 1, d), j, dd) == shift(gcl(comp(es, k, d), j, dd), k, 1, false),
{
    let a = comp(es, k, d);
    let b = comp(es, k + 1, d);
    lemma_comp(es, k, d);
    lemma_comp(es, k + 1, d);
    lemma_comp_tail(es, k, d, d, k + 1);
    assert forall|x: nat| #![trigger gnext(b, k, x)] #![trigger gcl(b, k, x)] gnext(b, k, x) == shift(gnext(a, k, x), k, 1, true) && gcl(b, k, x) == shift(
        gcl(a, k, x),
        k,
        1,
        false,
    ) by {
        lemma_scan_step(b, k, x);
        lemma_scan_step(a, k, x);
        lemma_scan_suffix(a, b, k, k + 1, x);
        lemma_gcl_ge(a, k, x);
        if x > 0 {
            lemma_gnext_ge(a, k + 1, dnext(a[k], x));
        }
    }
    lemma_scan_prefix(a, b, j, k, dd, 1, true, 1);
}

/// After a `)` at `k`, the completion has the same kinds of elements in
/// the same places: every scan stops where it did.
pub(super) proof fn lemma_comp_close(es: Seq<GTok>, k: int, d: nat, j: int, dd: nat)
    requires
        0 <= j,
        0 <= k < es.len(),
        d >= 1,
        es[k] is Close,
    ensures
        comp(es, k + 1, (d - 1) as nat).len() == comp(es, k, d).len(),
        gnext(comp(es, k + 1, (d - 1) as nat), j, dd) == gnext(comp(es, k, d), j, dd),
        gcl(comp(es, k + 1, (d - 1) as nat), j, dd) == gcl(comp(es, k, d), j, dd),
{
    let a = comp(es, k, d);
    let b = comp(es, k + 1, (d - 1) as nat);
    lemma_comp(es, k, d);
    lemma_comp(es, k + 1, (d - 1) as nat);
    if j <= a.len() {
        assert forall|i: int| 0 <= i < a.len() - j implies kind(#[trigger] a[j + i]) == kind(b[j + i]) by {
            if j + i != k {
                assert(a[j + i] == b[j + i]);
            }
        }
        lemma_scan_suffix(a, b, j, j, dd);
    }
}

// ---- An element's code, by what it reads ----

/// What element `i`'s code ([`ecode`]) reads: the element; its run of
/// literal characters (the one before it a character, it a run's first);
/// the literal and class tables' counts before it; whether its group is
/// optional, another alternative follows, its group captures, and the
/// register; and the code positions its targets name: its own, its next
/// separator's, its group's `)`'s and the one after.
pub(super) ghost struct Ef {
    pub(super) e: GTok,
    pub(super) prev: bool,
    pub(super) lit: bool,
    pub(super) nl: int,
    pub(super) nc: int,
    pub(super) opt: bool,
    pub(super) alt: bool,
    pub(super) cap: bool,
    pub(super) reg: int,
    pub(super) p0: int,
    pub(super) pn: int,
    pub(super) pg: int,
    pub(super) pg1: int,
}

/// The facts element `i` of `es`'s code reads.
pub(super) open spec fn facts(es: Seq<GTok>, i: int) -> Ef {
    Ef {
        e: es[i],
        prev: pchar(es, i - 1),
        lit: lit_start(es, i),
        nl: gnl(es, i),
        nc: gnc(es, i),
        opt: gopt(es, i),
        alt: galt(es, i),
        cap: gcap(es, i),
        reg: if es[i] is Close {
            gnr(es, gop(es, i))
        } else {
            gnr(es, i)
        },
        p0: cpos(es, i),
        pn: cpos(es, nxt(es, i)),
        pg: cpos(es, gclose(es, i)),
        pg1: cpos(es, gclose(es, i) + 1),
    }
}

/// [`ecode`] read off its facts.
pub(super) open spec fn ecode_of(f: Ef) -> Seq<Inst> {
    let sa = |off: int| Inst::Split { first: (f.p0 + off) as u32, second: (f.pn + 1) as u32 };
    match f.e {
        GTok::A(a) => seq![Inst::Assert(vm_anc(a))],
        GTok::P(t) => if f.prev && t is Char {
            Seq::empty()
        } else if f.lit {
            seq![Inst::Literal(f.nl as u32)]
        } else {
            tok_code(t, f.nc)
        },
        GTok::Open(c) => if f.opt {
            let o = Inst::Split { first: (f.p0 + 1) as u32, second: f.pg1 as u32 };
            if c {
                if f.alt {
                    seq![o, Inst::RegSavePos { reg: f.reg as u32 }, sa(3)]
                } else {
                    seq![o, Inst::RegSavePos { reg: f.reg as u32 }]
                }
            } else if f.alt {
                seq![o, sa(2)]
            } else {
                seq![o]
            }
        } else if c {
            if f.alt {
                seq![Inst::RegSavePos { reg: f.reg as u32 }, sa(2)]
            } else {
                seq![Inst::RegSavePos { reg: f.reg as u32 }]
            }
        } else if f.alt {
            seq![sa(1)]
        } else {
            Seq::empty()
        },
        GTok::Bar => seq![Inst::Jump(f.pg as u32)] + if f.alt {
            seq![sa(2)]
        } else {
            Seq::empty()
        },
        GTok::Close(_) => if f.cap {
            seq![Inst::Capture { group: (f.reg + 1) as u32, reg: f.reg as u32 }]
        } else {
            Seq::empty()
        },
    }
}

/// An element's code is [`ecode_of`] its [`facts`].
pub(super) proof fn lemma_ecode_of(es: Seq<GTok>, i: int)
    requires
        0 <= i < es.len(),
    ensures
        ecode(es, i) == ecode_of(facts(es, i)),
{
    let f = facts(es, i);
    if let GTok::P(t) = es[i] {
        assert(ecode(es, i) =~= ecode_of(f));
    } else if es[i] is Bar {
        assert(ecode(es, i) =~= ecode_of(f));
    }
}

// ---- Holes ----

/// The target an `|`'s `Jump` holds until its group's `)` is read.
pub(super) open spec fn hole_t() -> u32 {
    u32::MAX
}

/// Element `i` of `a` is an `|` whose group's `)`, at `k` or after, is
/// not read yet: its `Jump` is a hole.
pub(super) open spec fn hole(a: Seq<GTok>, k: int, i: int) -> bool {
    a[i] is Bar && gclose(a, i) >= k
}

/// [`ecode_of`] with a hole's `Jump` at [`hole_t`].
pub(super) open spec fn ecode_h(f: Ef, h: bool) -> Seq<Inst> {
    if h && f.e is Bar {
        ecode_of(f).update(0, Inst::Jump(hole_t()))
    } else {
        ecode_of(f)
    }
}

/// The code of the elements of `a` before `n`, the elements before `k`
/// read: [`gcode`] with every hole's `Jump` at [`hole_t`].
pub(super) open spec fn wcode(a: Seq<GTok>, k: int, n: int) -> Seq<Inst>
    decreases n,
{
    if n <= 0 {
        Seq::empty()
    } else {
        wcode(a, k, n - 1) + ecode_h(facts(a, n - 1), hole(a, k, n - 1))
    }
}

/// A hole leaves an element's code as long as it was.
pub(super) proof fn lemma_ecode_h_len(f: Ef, h: bool)
    ensures
        ecode_h(f, h).len() == ecode_of(f).len(),
        f.e is Bar ==> ecode_of(f).len() >= 1,
{
}

/// The code before element `n` is [`cpos`] long.
pub(super) proof fn lemma_wcode_len(a: Seq<GTok>, k: int, n: int)
    requires
        0 <= n <= a.len(),
    ensures
        wcode(a, k, n).len() == cpos(a, n),
    decreases n,
{
    if n > 0 {
        lemma_wcode_len(a, k, n - 1);
        lemma_ecode_of(a, n - 1);
        lemma_ecode_len(a, n - 1);
        lemma_ecode_h_len(facts(a, n - 1), hole(a, k, n - 1));
    }
}

/// The code before element `m` starts with the code before element
/// `n <= m`.
pub(super) proof fn lemma_wcode_prefix(a: Seq<GTok>, k: int, n: int, m: int)
    requires
        0 <= n <= m <= a.len(),
    ensures
        wcode(a, k, m).subrange(0, cpos(a, n)) == wcode(a, k, n),
        wcode(a, k, n).len() == cpos(a, n) <= wcode(a, k, m).len() == cpos(a, m),
    decreases m - n,
{
    lemma_wcode_len(a, k, n);
    lemma_wcode_len(a, k, m);
    lemma_cpos_mono(a, n, m);
    if n < m {
        lemma_wcode_prefix(a, k, n, m - 1);
        lemma_wcode_len(a, k, m - 1);
        assert(wcode(a, k, m).subrange(0, cpos(a, n)) =~= wcode(a, k, m - 1).subrange(0, cpos(a, n)));
    } else {
        assert(wcode(a, k, m).subrange(0, cpos(a, n)) =~= wcode(a, k, n));
    }
}

/// With no hole open, the code is [`gcode`].
pub(super) proof fn lemma_wcode_gcode(a: Seq<GTok>, k: int, n: int)
    requires
        0 <= n <= a.len(),
        forall|i: int| 0 <= i < n ==> !#[trigger] hole(a, k, i),
    ensures
        wcode(a, k, n) == gcode(a, n),
    decreases n,
{
    if n > 0 {
        lemma_wcode_gcode(a, k, n - 1);
        assert(!hole(a, k, n - 1));
        lemma_ecode_of(a, n - 1);
    }
}

// ---- Insertion and relocation ----

/// A target, an instruction put in at `s`: one on if it is past `s` and
/// no hole.
pub(super) open spec fn bt(t: u32, s: int) -> u32 {
    if t as int > s && t != hole_t() {
        (t + 1) as u32
    } else {
        t
    }
}

/// An instruction's targets, an instruction put in at `s` ([`bt`]).
pub(super) open spec fn bump(x: Inst, s: int) -> Inst {
    match x {
        Inst::Split { first, second } => Inst::Split { first: bt(first, s), second: bt(second, s) },
        Inst::Jump(t) => Inst::Jump(bt(t, s)),
        _ => x,
    }
}

/// Every instruction of `c`'s targets, an instruction put in at `s`.
pub(super) open spec fn reloc(c: Seq<Inst>, s: int) -> Seq<Inst> {
    Seq::new(c.len(), |y: int| bump(c[y], s))
}

/// The code `c` with `x` put in at `s`, the code after it moved one on
/// and every target past `s` with it.
pub(super) open spec fn ins(c: Seq<Inst>, s: int, x: Inst) -> Seq<Inst> {
    reloc(c, s).insert(s, x)
}

/// Element `i`'s targets in the code, read off its facts `f` with the
/// hole `h`, are all at or before `s`.
pub(super) open spec fn tgts_le(f: Ef, h: bool, s: int) -> bool {
    &&& 0 <= f.p0
    &&& f.p0 + ecode_of(f).len() <= s
    &&& f.e is Open && f.opt ==> 0 <= f.pg1 <= s
    &&& (f.e is Open || f.e is Bar) && f.alt ==> 0 <= f.pn && f.pn + 1 <= s
    &&& f.e is Bar && !h ==> 0 <= f.pg <= s
}

/// Element `i`'s targets, read off `f` with the hole `h`, are all past
/// `s`, and below `u32::MAX - 2`.
pub(super) open spec fn tgts_gt(f: Ef, h: bool, s: int) -> bool {
    &&& s >= 0
    &&& f.p0 >= s
    &&& f.pn >= s
    &&& f.e is Open && f.opt ==> f.pg1 > s
    &&& f.e is Bar && !h ==> f.pg > s
    &&& f.p0 + 3 < u32::MAX && f.pn + 3 < u32::MAX && f.pg + 3 < u32::MAX && f.pg1 + 3 < u32::MAX
}

/// `f` with every target position one on.
pub(super) open spec fn moved(f: Ef) -> Ef {
    Ef { p0: f.p0 + 1, pn: f.pn + 1, pg: f.pg + 1, pg1: f.pg1 + 1, ..f }
}

/// Code whose targets are all at or before `s` stays as it is.
pub(super) proof fn lemma_reloc_le(f: Ef, h: bool, s: int)
    requires
        tgts_le(f, h, s),
        s + 1 < u32::MAX,
    ensures
        reloc(ecode_h(f, h), s) == ecode_h(f, h),
{
    let c = ecode_h(f, h);
    assert forall|y: int| 0 <= y < c.len() implies #[trigger] bump(c[y], s) == c[y] by {}
    assert(reloc(c, s) =~= c);
}

/// Code whose targets are all past `s` moves them one on: it is the code
/// of the same facts one instruction on.
pub(super) proof fn lemma_reloc_gt(f: Ef, h: bool, s: int)
    requires
        tgts_gt(f, h, s),
    ensures
        reloc(ecode_h(f, h), s) == ecode_h(moved(f), h),
{
    let c = ecode_h(f, h);
    let m = ecode_h(moved(f), h);
    let g = moved(f);
    assert(m.len() == c.len());
    match f.e {
        GTok::Open(cp) => {
            if f.opt {
                assert(bump(Inst::Split { first: (f.p0 + 1) as u32, second: f.pg1 as u32 }, s) == Inst::Split {
                    first: (g.p0 + 1) as u32,
                    second: g.pg1 as u32,
                });
            }
            if f.alt {
                assert(bump(Inst::Split { first: (f.p0 + 2) as u32, second: (f.pn + 1) as u32 }, s) == Inst::Split {
                    first: (g.p0 + 2) as u32,
                    second: (g.pn + 1) as u32,
                });
                assert(bump(Inst::Split { first: (f.p0 + 1) as u32, second: (f.pn + 1) as u32 }, s) == Inst::Split {
                    first: (g.p0 + 1) as u32,
                    second: (g.pn + 1) as u32,
                });
            }
        },
        GTok::Bar => {
            if !h {
                assert(bump(Inst::Jump(f.pg as u32), s) == Inst::Jump(g.pg as u32));
            }
            if f.alt {
                assert(bump(Inst::Split { first: (f.p0 + 2) as u32, second: (f.pn + 1) as u32 }, s) == Inst::Split {
                    first: (g.p0 + 2) as u32,
                    second: (g.pn + 1) as u32,
                });
            }
        },
        _ => {},
    }
    assert forall|y: int| 0 <= y < c.len() implies #[trigger] bump(c[y], s) == m[y] by {}
    assert(reloc(c, s) =~= m);
}

/// The relocation of code one part after another is each part's.
pub(super) proof fn lemma_reloc_cat(c: Seq<Inst>, e: Seq<Inst>, s: int)
    ensures
        reloc(c + e, s) == reloc(c, s) + reloc(e, s),
{
    assert(reloc(c + e, s) =~= reloc(c, s) + reloc(e, s));
}

/// Putting in at `s` and then appending is appending to the put-in
/// code.
pub(super) proof fn lemma_ins_cat(c: Seq<Inst>, e: Seq<Inst>, s: int, x: Inst)
    requires
        0 <= s <= c.len(),
    ensures
        ins(c + e, s, x) == ins(c, s, x) + reloc(e, s),
{
    lemma_reloc_cat(c, e, s);
    assert(reloc(c + e, s).insert(s, x) =~= reloc(c, s).insert(s, x) + reloc(e, s));
}

/// How long [`ecode_of`] is.
pub(super) open spec fn esz(f: Ef) -> int {
    match f.e {
        GTok::A(_) => 1,
        GTok::P(t) => if f.prev && t is Char {
            0
        } else if f.lit {
            1
        } else {
            tok_code(t, 0).len() as int
        },
        GTok::Open(c) => (if c && f.opt {
            2int
        } else if c || f.opt {
            1int
        } else {
            0int
        }) + if f.alt {
            1int
        } else {
            0int
        },
        GTok::Bar => if f.alt {
            2
        } else {
            1
        },
        GTok::Close(_) => if f.cap {
            1
        } else {
            0
        },
    }
}

/// [`ecode_of`] is [`esz`] long, and so is an element's code.
pub(super) proof fn lemma_esz(es: Seq<GTok>, i: int)
    requires
        0 <= i < es.len(),
    ensures
        esize(es, i) == esz(facts(es, i)),
        ecode_of(facts(es, i)).len() == esz(facts(es, i)),
{
    let f = facts(es, i);
    lemma_ecode_of(es, i);
    lemma_ecode_len(es, i);
    if let GTok::P(t) = f.e {
        assert(tok_code(t, f.nc).len() == tok_code(t, 0).len());
    }
}

/// Two elements' facts that make the same code: the same element, run,
/// tables, group and register, and the same targets where the code has
/// them (the hole `h` aside).
pub(super) open spec fn agree(f: Ef, g: Ef, h: bool) -> bool {
    &&& f.e == g.e && f.prev == g.prev && f.lit == g.lit && f.nl == g.nl && f.nc == g.nc && f.cap == g.cap
    &&& f.reg == g.reg
    &&& f.e is Open ==> f.opt == g.opt
    &&& (f.e is Open || f.e is Bar) ==> f.alt == g.alt && f.p0 == g.p0
    &&& f.e is Open && f.opt ==> f.pg1 == g.pg1
    &&& (f.e is Open || f.e is Bar) && f.alt ==> f.pn == g.pn
    &&& f.e is Bar && !h ==> f.pg == g.pg
}

/// Facts that [`agree`] make the same code.
pub(super) proof fn lemma_agree(f: Ef, g: Ef, h: bool)
    requires
        agree(f, g, h),
    ensures
        ecode_h(f, h) == ecode_h(g, h),
{
    if f.e is Bar {
        if h {
            assert(ecode_h(f, h) =~= ecode_h(g, h));
        } else {
            assert(ecode_of(f) =~= ecode_of(g));
        }
    }
}

// ---- Positions ----

/// Elements whose code is as long, but element `l`'s, `delta` longer:
/// the code of every element past `l` starts `delta` on.
pub(super) proof fn lemma_cpos_shift(a: Seq<GTok>, b: Seq<GTok>, m: int, l: int, delta: int)
    requires
        0 <= m,
        forall|i: int| 0 <= i < m ==> #[trigger] esize(b, i) == esize(a, i) + if i == l {
            delta
        } else {
            0
        },
    ensures
        forall|x: int| 0 <= x <= m ==> #[trigger] cpos(b, x) == cpos(a, x) + if x > l && l >= 0 {
            delta
        } else {
            0
        },
    decreases m,
{
    if m > 0 {
        lemma_cpos_shift(a, b, m - 1, l, delta);
        assert(cpos(b, m) == cpos(b, m - 1) + esize(b, m - 1));
        assert(cpos(a, m) == cpos(a, m - 1) + esize(a, m - 1));
    } else {
        assert(cpos(b, 0) == 0 && cpos(a, 0) == 0);
    }
}

/// The code of the elements before `m` is no shorter than that of those
/// before `n <= m`, and is at least one longer when an element between
/// has code.
pub(super) proof fn lemma_cpos_mono(es: Seq<GTok>, n: int, m: int)
    requires
        0 <= n <= m <= es.len(),
    ensures
        cpos(es, n) <= cpos(es, m),
        n < m ==> cpos(es, n) + esize(es, n) <= cpos(es, m),
    decreases m - n,
{
    if n < m {
        lemma_cpos_mono(es, n, m - 1);
        lemma_ecode_len(es, m - 1);
        assert(cpos(es, m) == cpos(es, m - 1) + esize(es, m - 1));
    }
}

/// Two runs of elements alike before `n`: their capturing `(`s
/// ([`gnr`]) and class table entries ([`gnc`]) before `n` are as many,
/// and alike through `n`, their literal runs ([`gnl`]) too.
pub(super) proof fn lemma_counts_prefix(a: Seq<GTok>, b: Seq<GTok>, n: int)
    requires
        0 <= n,
        n <= a.len(),
        n <= b.len(),
        forall|i: int| 0 <= i < n ==> #[trigger] a[i] == b[i],
    ensures
        gnr(a, n) == gnr(b, n),
        gnc(a, n) == gnc(b, n),
        (n < a.len() && n < b.len() && a[n] == b[n]) || (n > 0 && !pchar(a, n - 1)) || n == 0 ==> gnl(a, n) == gnl(b, n),
    decreases n,
{
    if n > 0 {
        lemma_counts_prefix(a, b, n - 1);
        assert(a[n - 1] == b[n - 1]);
        if n - 1 > 0 {
            assert(a[n - 2] == b[n - 2]);
        }
        assert(pchar(a, n - 1) == pchar(b, n - 1));
        assert(pchar(a, n - 2) == pchar(b, n - 2));
    }
}

/// A `(` at `p` whose `)` is at `k`, or an `|` at `p` whose next
/// separator is the `)` at `k`: a scan from before it for its own next
/// separator or `)` stops before `k` only at or before `p`. Between `p`
/// and `k` the elements are in `p`'s group, and a scan from before `p`
/// that went past it is inside that group, which `k` closes.
pub(super) proof fn lemma_nest(a: Seq<GTok>, k: int, p: int, i: int)
    requires
        0 <= i < p < k < a.len(),
        a[k] is Close,
        (a[p] is Open && gcl(a, p + 1, 0) == k) || (a[p] is Bar && gnext(a, p + 1, 0) == k),
    ensures
        gnext(a, i + 1, 0) < k ==> gnext(a, i + 1, 0) <= p,
        gcl(a, i + 1, 0) < k ==> gcl(a, i + 1, 0) < p,
{
    crate::direct::grp_common::lemma_gnext_gcl(a, p + 1, 0);
    assert(gcl(a, p + 1, 0) == k);
    lemma_scan_pass(a, i + 1, 0, p);
    let e = sdep(a, i + 1, 0, p);
    lemma_scan_step(a, p, e);
    lemma_gnext_ge(a, k + 1, 0);
    lemma_gcl_ge(a, k + 1, 0);
    if a[p] is Open {
        lemma_scan_skip(a, p + 1, e);
        lemma_gnext_ge(a, k + 1, e);
        lemma_gcl_ge(a, k + 1, e);
    } else if e > 0 {
        lemma_scan_skip(a, p + 1, (e - 1) as nat);
        lemma_gnext_ge(a, k + 1, (e - 1) as nat);
        lemma_gcl_ge(a, k + 1, (e - 1) as nat);
    }
}

// ---- An `|` (the first insertion lemma and the later ones) ----

/// The positions the code is written with stay far below `u32::MAX`.
pub(super) open spec fn small(k: int, d: nat) -> bool {
    k + d < 0x1000_0000
}

/// An `|` read at `k`, `d` groups open, the elements before it in the
/// completion `a`: `l`, an `|` or `(`, is the innermost open group's last
/// separator (its next separator is the `)` at `k`, and no other's is),
/// and no hole is past it.
pub(super) open spec fn bar_at(es: Seq<GTok>, k: int, d: nat, l: int) -> bool {
    let a = comp(es, k, d);
    &&& 0 <= l < k < es.len()
    &&& d >= 1
    &&& small(k, d)
    &&& es[k] is Bar
    &&& a[l] is Open || a[l] is Bar
    &&& nxt(a, l) == k
    &&& forall|i: int| 0 <= i < k && i != l && (a[i] is Open || a[i] is Bar) ==> #[trigger] nxt(a, i) != k
    &&& forall|i: int| 0 <= i < k && #[trigger] hole(a, k, i) ==> i <= l
}

/// After an `|`, element `i`'s facts before it: the same but for the
/// targets, and the next alternative of `l`.
pub(super) proof fn lemma_bar_facts(es: Seq<GTok>, k: int, d: nat, l: int, i: int)
    requires
        bar_at(es, k, d, l),
        0 <= i < k,
    ensures
        ({
            let a = comp(es, k, d);
            let b = comp(es, k + 1, d);
            let fa = facts(a, i);
            let fb = facts(b, i);
            &&& b[i] == a[i]
            &&& nxt(b, i) == shift(nxt(a, i), k, 1, true)
            &&& gclose(b, i) == shift(gclose(a, i), k, 1, false)
            &&& i < nxt(a, i) <= a.len() && i < gclose(a, i) <= a.len()
            &&& hole(b, k + 1, i) == hole(a, k, i)
            &&& fb.e == fa.e && fb.prev == fa.prev && fb.lit == fa.lit && fb.nl == fa.nl && fb.nc == fa.nc
            &&& fb.cap == fa.cap && fb.reg == fa.reg
            &&& fa.e is Open ==> fb.opt == fa.opt
            &&& (fa.e is Open || fa.e is Bar) ==> fb.alt == (fa.alt || i == l)
            &&& i == l ==> !fa.alt
            &&& esz(fb) == esz(fa) + if i == l {
                1int
            } else {
                0int
            }
        }),
{
    let a = comp(es, k, d);
    let b = comp(es, k + 1, d);
    lemma_comp(es, k, d);
    lemma_comp(es, k + 1, d);
    lemma_comp_bar(es, k, d, i + 1, 0);
    lemma_gnext_ge(a, i + 1, 0);
    lemma_gcl_ge(a, i + 1, 0);
    assert forall|x: int| 0 <= x < i + 1 implies #[trigger] a[x] == b[x] by {}
    lemma_counts_prefix(a, b, i);
    lemma_gob_prefix(a, b, i, 0);
    lemma_gob_lt(a, i, 0);
    let g = gop(a, i);
    if 0 <= g {
        lemma_counts_prefix(a, b, g);
    }
    assert(pchar(a, i + 1) == pchar(b, i + 1));
    assert(pchar(a, i - 1) == pchar(b, i - 1));
    if i == l {
        assert(a[k] is Close);
    }
}

/// After an `|`, the code of every element past `l` starts one on.
pub(super) proof fn lemma_bar_cpos(es: Seq<GTok>, k: int, d: nat, l: int)
    requires
        bar_at(es, k, d, l),
    ensures
        forall|x: int| 0 <= x <= k ==> #[trigger] cpos(comp(es, k + 1, d), x) == cpos(comp(es, k, d), x) + if x > l {
            1int
        } else {
            0int
        },
{
    let a = comp(es, k, d);
    let b = comp(es, k + 1, d);
    lemma_comp(es, k, d);
    lemma_comp(es, k + 1, d);
    assert forall|i: int| 0 <= i < k implies #[trigger] esize(b, i) == esize(a, i) + if i == l {
        1int
    } else {
        0int
    } by {
        lemma_bar_facts(es, k, d, l, i);
        lemma_esz(a, i);
        lemma_esz(b, i);
    }
    lemma_cpos_shift(a, b, k, l, 1);
}

/// The `Split` an `|` at `k` puts in after `l`'s code (at `s`): on into
/// the alternative `l` starts, or past the `Jump` the `|` emits next.
pub(super) open spec fn bar_split(es: Seq<GTok>, k: int, d: nat, l: int) -> Inst {
    let a = comp(es, k, d);
    Inst::Split { first: (cpos(a, l + 1) + 1) as u32, second: (cpos(a, k) + 2) as u32 }
}

/// After an `|`, an element before `l`: its code is as it was, and every
/// target in it is at or before `l`'s code's end.
proof fn lemma_bar_before(es: Seq<GTok>, k: int, d: nat, l: int, i: int)
    requires
        bar_at(es, k, d, l),
        0 <= i < l,
    ensures
        ({
            let a = comp(es, k, d);
            let b = comp(es, k + 1, d);
            &&& ecode_h(facts(b, i), hole(b, k + 1, i)) == ecode_h(facts(a, i), hole(a, k, i))
            &&& tgts_le(facts(a, i), hole(a, k, i), cpos(a, l + 1))
        }),
{
    let a = comp(es, k, d);
    let b = comp(es, k + 1, d);
    lemma_comp(es, k, d);
    lemma_bar_facts(es, k, d, l, i);
    lemma_bar_cpos(es, k, d, l);
    crate::direct::grp_common::lemma_gnext_gcl(a, l + 1, 0);
    lemma_nest(a, k, l, i);
    lemma_esz(a, i);
    lemma_cpos_mono(a, i, l);
    lemma_cpos_mono(a, l, l + 1);
    let fa = facts(a, i);
    let h = hole(a, k, i);
    let n = nxt(a, i);
    let g = gclose(a, i);
    if (fa.e is Open || fa.e is Bar) && fa.alt {
        assert(n < k);
        lemma_esz(a, n);
        lemma_cpos_mono(a, n, l + 1);
    }
    if fa.e is Open && fa.opt {
        assert(g < k);
        lemma_cpos_mono(a, g + 1, l);
    }
    if fa.e is Bar && !h {
        lemma_cpos_mono(a, g, l);
    }
    let fb = facts(b, i);
    let s = cpos(a, l + 1);
    lemma_gcode_len(a, i);
    lemma_gcode_len(a, n);
    lemma_gcode_len(a, g);
    if g + 1 <= a.len() {
        lemma_gcode_len(a, g + 1);
    }
    assert(hole(b, k + 1, i) == h);
    assert(fb.p0 == fa.p0);
    if (fa.e is Open || fa.e is Bar) && fa.alt {
        assert(nxt(b, i) == n);
        assert(fb.pn == fa.pn);
        assert(fa.pn + 1 <= s);
    }
    if fa.e is Open && fa.opt {
        assert(gclose(b, i) == g);
        assert(fb.pg1 == fa.pg1);
        assert(fa.pg1 <= s);
    }
    if fa.e is Bar && !h {
        assert(fb.pg == fa.pg);
    }
    assert(agree(fb, fa, h));
    assert(fa.p0 + ecode_of(fa).len() <= s);
    assert(tgts_le(fa, h, s));
    lemma_agree(fb, fa, h);
}

/// After an `|`, `l` itself: its code gains the `Split`, which goes in
/// at the end of it.
proof fn lemma_bar_at_l(es: Seq<GTok>, k: int, d: nat, l: int)
    requires
        bar_at(es, k, d, l),
    ensures
        ({
            let a = comp(es, k, d);
            let b = comp(es, k + 1, d);
            &&& ecode_h(facts(b, l), hole(b, k + 1, l)) == ecode_h(facts(a, l), hole(a, k, l)).push(bar_split(es, k, d, l))
            &&& tgts_le(facts(a, l), hole(a, k, l), cpos(a, l + 1))
            &&& cpos(a, l + 1) == cpos(a, l) + esz(facts(a, l))
        }),
{
    let a = comp(es, k, d);
    let b = comp(es, k + 1, d);
    lemma_comp(es, k, d);
    lemma_bar_facts(es, k, d, l, l);
    lemma_bar_cpos(es, k, d, l);
    lemma_esz(a, l);
    crate::direct::grp_common::lemma_gnext_gcl(a, l + 1, 0);
    assert(gclose(a, l) == k);
    let fa = facts(a, l);
    let fb = facts(b, l);
    lemma_gcode_len(a, l);
    assert(cpos(a, l + 1) == cpos(a, l) + esize(a, l));
    assert(fb.p0 == fa.p0);
    assert(nxt(b, l) == k);
    assert(fb.pn == cpos(a, k) + 1);
    assert(gclose(b, l) == k + 1);
    assert(b[k + 1] == GTok::Close(false));
    assert(!fa.opt && !fb.opt);
    assert(fb.alt && !fa.alt);
    assert(hole(b, k + 1, l) == hole(a, k, l));
    assert(tgts_le(fa, hole(a, k, l), cpos(a, l + 1)));
    assert(ecode_h(fb, hole(b, k + 1, l)) =~= ecode_h(fa, hole(a, k, l)).push(bar_split(es, k, d, l)));
}

/// Where an `|` at `k` puts its `Split`: just after `l`'s code, a `(`'s
/// `RegSavePos` when it captures, an `|`'s `Jump`.
pub(super) proof fn lemma_bar_slot(es: Seq<GTok>, k: int, d: nat, l: int)
    requires
        bar_at(es, k, d, l),
    ensures
        cpos(comp(es, k, d), l + 1) == cpos(comp(es, k, d), l) + if comp(es, k, d)[l] == GTok::Open(true) || comp(es, k, d)[l]
            is Bar {
            1int
        } else {
            0int
        },
{
    lemma_bar_at_l(es, k, d, l);
    let a = comp(es, k, d);
    lemma_comp(es, k, d);
    crate::direct::grp_common::lemma_gnext_gcl(a, l + 1, 0);
    assert(!facts(a, l).alt && !facts(a, l).opt);
}

/// After an `|`, an element past `l`: its code is as it was, every
/// target one on, and every target in it is past `l`'s code's end.
#[verifier::spinoff_prover]
proof fn lemma_bar_after(es: Seq<GTok>, k: int, d: nat, l: int, i: int)
    requires
        bar_at(es, k, d, l),
        l < i < k,
    ensures
        ({
            let a = comp(es, k, d);
            let b = comp(es, k + 1, d);
            &&& ecode_h(facts(b, i), hole(b, k + 1, i)) == ecode_h(moved(facts(a, i)), hole(a, k, i))
            &&& tgts_gt(facts(a, i), hole(a, k, i), cpos(a, l + 1))
        }),
{
    let a = comp(es, k, d);
    let b = comp(es, k + 1, d);
    lemma_bar_after_ef(es, k, d, l, i);
    lemma_agree(facts(b, i), moved(facts(a, i)), hole(a, k, i));
}

/// [`lemma_bar_after`]'s facts: element `i`'s after the `|` agree with
/// its own moved on, and its targets are past `l`'s code's end. A lemma
/// of its own (VS-wany, #1971: headroom only), whose context holds no
/// instruction's code. Its two halves are lemmas of their own (VS-propw,
/// #2118: headroom only).
proof fn lemma_bar_after_ef(es: Seq<GTok>, k: int, d: nat, l: int, i: int)
    requires
        bar_at(es, k, d, l),
        l < i < k,
    ensures
        ({
            let a = comp(es, k, d);
            let b = comp(es, k + 1, d);
            &&& agree(facts(b, i), moved(facts(a, i)), hole(a, k, i))
            &&& hole(b, k + 1, i) == hole(a, k, i)
            &&& tgts_gt(facts(a, i), hole(a, k, i), cpos(a, l + 1))
        }),
{
    lemma_bar_after_ag(es, k, d, l, i);
    lemma_bar_after_tg(es, k, d, l, i);
}

/// [`lemma_bar_after_ef`]'s targets: element `i`'s are past `l`'s code's
/// end.
#[verifier::spinoff_prover]
proof fn lemma_bar_after_tg(es: Seq<GTok>, k: int, d: nat, l: int, i: int)
    requires
        bar_at(es, k, d, l),
        l < i < k,
    ensures
        tgts_gt(facts(comp(es, k, d), i), hole(comp(es, k, d), k, i), cpos(comp(es, k, d), l + 1)),
{
    // The code is read through `lemma_agree` alone.
    hide(ecode_of);
    let a = comp(es, k, d);
    lemma_comp(es, k, d);
    lemma_bar_facts(es, k, d, l, i);
    lemma_bar_cpos(es, k, d, l);
    lemma_esz(a, i);
    lemma_cpos_mono(a, l + 1, i);
    let fa = facts(a, i);
    let h = hole(a, k, i);
    let n = nxt(a, i);
    let g = gclose(a, i);
    assert(!h);
    lemma_cpos_mono(a, i, n);
    lemma_cpos_mono(a, i, g);
    lemma_gcode_len(a, a.len() as int);
    lemma_cpos_mono(a, n, a.len() as int);
    lemma_cpos_mono(a, g, a.len() as int);
    if g + 1 <= a.len() {
        lemma_cpos_mono(a, i, g + 1);
        lemma_cpos_mono(a, g + 1, a.len() as int);
    }
    if (fa.e is Open || fa.e is Bar) && fa.alt {
        assert(n < k);
    }
    if fa.e is Open && fa.opt {
        assert(g < k);
    }
    let s = cpos(a, l + 1);
    lemma_gcode_len(a, l + 1);
    lemma_gcode_len(a, i);
    lemma_gcode_len(a, n);
    lemma_gcode_len(a, g);
    if g + 1 <= a.len() {
        lemma_gcode_len(a, g + 1);
    }
    if fa.e is Open && fa.opt {
        assert(fa.pg1 > s);
    }
    if fa.e is Bar {
        assert(fa.pg > s);
    }
    assert(tgts_gt(fa, h, s));
}

/// [`lemma_bar_after_ef`]'s facts: element `i`'s after the `|` agree with
/// its own moved on.
#[verifier::spinoff_prover]
proof fn lemma_bar_after_ag(es: Seq<GTok>, k: int, d: nat, l: int, i: int)
    requires
        bar_at(es, k, d, l),
        l < i < k,
    ensures
        ({
            let a = comp(es, k, d);
            let b = comp(es, k + 1, d);
            &&& agree(facts(b, i), moved(facts(a, i)), hole(a, k, i))
            &&& hole(b, k + 1, i) == hole(a, k, i)
        }),
{
    // The code is read through `lemma_agree` alone.
    hide(ecode_of);
    let a = comp(es, k, d);
    let b = comp(es, k + 1, d);
    lemma_comp(es, k, d);
    lemma_bar_facts(es, k, d, l, i);
    lemma_bar_cpos(es, k, d, l);
    lemma_esz(a, i);
    lemma_cpos_mono(a, l + 1, i);
    let fa = facts(a, i);
    let h = hole(a, k, i);
    let n = nxt(a, i);
    let g = gclose(a, i);
    assert(!h);
    lemma_cpos_mono(a, i, n);
    lemma_cpos_mono(a, i, g);
    lemma_gcode_len(a, a.len() as int);
    lemma_cpos_mono(a, n, a.len() as int);
    lemma_cpos_mono(a, g, a.len() as int);
    if g + 1 <= a.len() {
        lemma_cpos_mono(a, i, g + 1);
        lemma_cpos_mono(a, g + 1, a.len() as int);
    }
    if (fa.e is Open || fa.e is Bar) && fa.alt {
        assert(n < k);
    }
    if fa.e is Open && fa.opt {
        assert(g < k);
    }
    let fb = facts(b, i);
    let s = cpos(a, l + 1);
    lemma_gcode_len(a, l + 1);
    lemma_gcode_len(a, i);
    lemma_gcode_len(a, n);
    lemma_gcode_len(a, g);
    if g + 1 <= a.len() {
        lemma_gcode_len(a, g + 1);
    }
    assert(hole(b, k + 1, i) == h);
    assert(fb.p0 == fa.p0 + 1);
    if (fa.e is Open || fa.e is Bar) && fa.alt {
        assert(nxt(b, i) == n);
        assert(fb.pn == fa.pn + 1);
    }
    if fa.e is Open && fa.opt {
        assert(gclose(b, i) == g);
        assert(fb.pg1 == fa.pg1 + 1);
        assert(fa.pg1 > s);
    }
    if fa.e is Bar {
        assert(gclose(b, i) == g);
        assert(fb.pg == fa.pg + 1);
        assert(fa.pg > s);
    }
    assert(agree(fb, moved(fa), h));
}

/// The insertion at an `|` (the first of its group's or a later one):
/// the code before the `|` after it is the code before it with
/// [`bar_split`] put in at the end of `l`'s code, and every target past
/// that point one on.
pub(super) proof fn lemma_bar_code(es: Seq<GTok>, k: int, d: nat, l: int, n: int)
    requires
        bar_at(es, k, d, l),
        0 <= n <= k,
    ensures
        ({
            let a = comp(es, k, d);
            let b = comp(es, k + 1, d);
            let s = cpos(a, l + 1);
            &&& n <= l ==> wcode(b, k + 1, n) == wcode(a, k, n) && reloc(wcode(a, k, n), s) == wcode(a, k, n)
            &&& n > l ==> wcode(b, k + 1, n) == ins(wcode(a, k, n), s, bar_split(es, k, d, l))
            &&& n == l + 1 ==> reloc(wcode(a, k, n), s) == wcode(a, k, n)
        }),
    decreases n,
{
    let a = comp(es, k, d);
    let b = comp(es, k + 1, d);
    let s = cpos(a, l + 1);
    lemma_comp(es, k, d);
    lemma_cpos_mono(a, 0, l + 1);
    lemma_gcode_len(a, a.len() as int);
    lemma_cpos_mono(a, l + 1, a.len() as int);
    if n == 0 {
        assert(reloc(Seq::<Inst>::empty(), s) =~= Seq::<Inst>::empty());
    } else {
        let i = n - 1;
        lemma_bar_code(es, k, d, l, i);
        let ca = wcode(a, k, i);
        let ea = ecode_h(facts(a, i), hole(a, k, i));
        assert(wcode(a, k, n) == ca + ea);
        assert(wcode(b, k + 1, n) == wcode(b, k + 1, i) + ecode_h(facts(b, i), hole(b, k + 1, i)));
        lemma_wcode_len(a, k, i);
        if i < l {
            lemma_bar_before(es, k, d, l, i);
            lemma_reloc_le(facts(a, i), hole(a, k, i), s);
            lemma_reloc_cat(ca, ea, s);
        } else if i == l {
            lemma_bar_at_l(es, k, d, l);
            lemma_reloc_le(facts(a, i), hole(a, k, i), s);
            lemma_reloc_cat(ca, ea, s);
            lemma_wcode_len(a, k, n);
            assert(reloc(wcode(a, k, n), s) == wcode(a, k, n));
            assert(reloc(ca + ea, s).insert(s, bar_split(es, k, d, l)) =~= (ca + ea).push(bar_split(es, k, d, l)));
        } else {
            lemma_bar_after(es, k, d, l, i);
            lemma_reloc_gt(facts(a, i), hole(a, k, i), s);
            lemma_cpos_mono(a, l + 1, i);
            lemma_ins_cat(ca, ea, s, bar_split(es, k, d, l));
        }
    }
}

// ---- A piece, an anchor or a `(`: no insertion ----

/// A piece or an anchor at `k`, the open groups as they were, or a `(`,
/// one more.
pub(super) open spec fn tr_at(es: Seq<GTok>, k: int, d: nat, d2: nat) -> bool {
    &&& 0 <= k < es.len()
    &&& d >= 1
    &&& small(k, d2)
    &&& ((es[k] is P || es[k] is A) && d2 == d) || (es[k] is Open && d2 == d + 1)
}

/// After a piece, an anchor or a `(`, an element before it: its code
/// and its hole are as they were, but a literal character just before a
/// character, whose run goes on.
pub(super) proof fn lemma_tr_elem(es: Seq<GTok>, k: int, d: nat, d2: nat, i: int)
    requires
        tr_at(es, k, d, d2),
        0 <= i < k,
        i + 1 < k || !pchar(es, i) || !pchar(es, k),
    ensures
        ({
            let a = comp(es, k, d);
            let b = comp(es, k + 1, d2);
            &&& hole(b, k + 1, i) == hole(a, k, i)
            &&& esize(b, i) == esize(a, i)
            &&& ecode_h(facts(b, i), hole(b, k + 1, i)) == ecode_h(facts(a, i), hole(a, k, i))
        }),
{
    let a = comp(es, k, d);
    let b = comp(es, k + 1, d2);
    lemma_comp(es, k, d);
    lemma_comp(es, k + 1, d2);
    let dl = d2 - d + 1;
    if es[k] is Open {
        lemma_comp_open(es, k, d, i + 1, 0);
    } else {
        lemma_comp_piece(es, k, d, i + 1, 0);
    }
    lemma_gnext_ge(a, i + 1, 0);
    lemma_gcl_ge(a, i + 1, 0);
    assert forall|x: int| 0 <= x < i + 1 implies #[trigger] a[x] == b[x] by {}
    lemma_counts_prefix(a, b, i);
    lemma_gob_prefix(a, b, i, 0);
    lemma_gob_lt(a, i, 0);
    let g0 = gop(a, i);
    if 0 <= g0 {
        lemma_counts_prefix(a, b, g0);
    }
    assert(pchar(a, i - 1) == pchar(b, i - 1));
    assert(lit_start(a, i) == lit_start(b, i));
    let fa = facts(a, i);
    let fb = facts(b, i);
    let n = nxt(a, i);
    let g = gclose(a, i);
    if 0 <= n < a.len() && n >= k {
        assert(a[n] is Close && b[n + dl] is Close);
    }
    if 0 <= g < a.len() && g >= k {
        assert(a[g] == GTok::Close(false) && b[g + dl] == GTok::Close(false));
    }
    assert(fb.alt == fa.alt && fb.opt == fa.opt);
    lemma_esz(a, i);
    lemma_esz(b, i);
    lemma_tr_cpos(es, k, d, d2);
    let h = hole(a, k, i);
    if (fa.e is Open || fa.e is Bar) && fa.alt {
        assert(n < k);
    }
    if fa.e is Open && fa.opt {
        assert(g < k);
    }
    if fa.e is Bar && !h {
        assert(g < k);
    }
    assert(agree(fb, fa, h));
    lemma_agree(fb, fa, h);
}

/// After a piece, an anchor or a `(`, the code of an element before it
/// is as long as it was.
proof fn lemma_tr_size(es: Seq<GTok>, k: int, d: nat, d2: nat, i: int)
    requires
        tr_at(es, k, d, d2),
        0 <= i < k,
    ensures
        esize(comp(es, k + 1, d2), i) == esize(comp(es, k, d), i),
{
    let a = comp(es, k, d);
    let b = comp(es, k + 1, d2);
    lemma_comp(es, k, d);
    lemma_comp(es, k + 1, d2);
    let dl = d2 - d + 1;
    if es[k] is Open {
        lemma_comp_open(es, k, d, i + 1, 0);
    } else {
        lemma_comp_piece(es, k, d, i + 1, 0);
    }
    lemma_gnext_ge(a, i + 1, 0);
    lemma_gcl_ge(a, i + 1, 0);
    assert forall|x: int| 0 <= x < i + 1 implies #[trigger] a[x] == b[x] by {}
    lemma_gob_prefix(a, b, i, 0);
    lemma_gob_lt(a, i, 0);
    let n = nxt(a, i);
    let g = gclose(a, i);
    if 0 <= n < a.len() && n >= k {
        assert(a[n] is Close && b[n + dl] is Close);
    }
    if 0 <= g < a.len() && g >= k {
        assert(a[g] == GTok::Close(false) && b[g + dl] == GTok::Close(false));
    }
    assert(pchar(a, i - 1) == pchar(b, i - 1));
    lemma_esz(a, i);
    lemma_esz(b, i);
    assert(esz(facts(b, i)) == esz(facts(a, i)));
}

/// After a piece, an anchor or a `(`, the code of every element before
/// it starts where it did.
pub(super) proof fn lemma_tr_cpos(es: Seq<GTok>, k: int, d: nat, d2: nat)
    requires
        tr_at(es, k, d, d2),
    ensures
        forall|x: int| 0 <= x <= k ==> #[trigger] cpos(comp(es, k + 1, d2), x) == cpos(comp(es, k, d), x),
{
    let a = comp(es, k, d);
    let b = comp(es, k + 1, d2);
    assert forall|x: int| 0 <= x < k implies #[trigger] esize(b, x) == esize(a, x) + if x == -1 {
        0int
    } else {
        0int
    } by {
        lemma_tr_size(es, k, d, d2, x);
    }
    lemma_cpos_shift(a, b, k, -1, 0);
}

/// After a piece, an anchor or a `(`, the code before the elements
/// before `m` is as it was: but a run of literal characters it goes on.
pub(super) proof fn lemma_tr_code(es: Seq<GTok>, k: int, d: nat, d2: nat, m: int)
    requires
        tr_at(es, k, d, d2),
        0 <= m <= k,
        m < k || k == 0 || !pchar(es, k - 1) || !pchar(es, k),
    ensures
        wcode(comp(es, k + 1, d2), k + 1, m) == wcode(comp(es, k, d), k, m),
    decreases m,
{
    if m > 0 {
        lemma_tr_code(es, k, d, d2, m - 1);
        lemma_comp(es, k, d);
        lemma_tr_elem(es, k, d, d2, m - 1);
    }
}

// ---- A `)`: its holes filled ----

/// The code before element `n`, the elements before `k` read and the
/// holes of the group a `)` at `k` closes filled below `lim`.
pub(super) open spec fn wfill(a: Seq<GTok>, k: int, n: int, lim: int) -> Seq<Inst>
    decreases n,
{
    if n <= 0 {
        Seq::empty()
    } else {
        wfill(a, k, n - 1, lim) + ecode_h(
            facts(a, n - 1),
            hole(a, k, n - 1) && (gclose(a, n - 1) > k || n - 1 >= lim),
        )
    }
}

/// None filled is the code with every hole; all filled, the code with
/// the holes of the groups still open after the `)`.
pub(super) proof fn lemma_wfill_ends(a: Seq<GTok>, k: int, n: int)
    requires
        0 <= n <= k,
    ensures
        wfill(a, k, n, 0) == wcode(a, k, n),
        wfill(a, k, n, k) == wcode(a, k + 1, n),
    decreases n,
{
    if n > 0 {
        lemma_wfill_ends(a, k, n - 1);
    }
}

/// Filling the hole of the `|` at `bb`, the one hole of the group a `)`
/// at `k` closes from `lim1` to `lim2`: its `Jump` goes to the code's
/// end.
pub(super) proof fn lemma_wfill_step(a: Seq<GTok>, k: int, n: int, lim1: int, lim2: int, bb: int)
    requires
        0 <= n <= k < a.len(),
        lim1 <= bb < lim2,
        0 <= bb,
        a[bb] is Bar,
        gclose(a, bb) == k,
        forall|i: int| 0 <= i < k && lim1 <= i < lim2 && i != bb && hole(a, k, i) ==> #[trigger] gclose(a, i) > k,
    ensures
        bb < n ==> wfill(a, k, n, lim2) == wfill(a, k, n, lim1).update(cpos(a, bb), Inst::Jump(cpos(a, k) as u32)),
        bb >= n ==> wfill(a, k, n, lim2) == wfill(a, k, n, lim1),
        wfill(a, k, n, lim1).len() == cpos(a, n),
    decreases n,
{
    if n > 0 {
        let i = n - 1;
        lemma_wfill_step(a, k, i, lim1, lim2, bb);
        let f = facts(a, i);
        lemma_esz(a, i);
        lemma_ecode_h_len(f, true);
        assert(wfill(a, k, n, lim1).len() == cpos(a, n));
        if i == bb {
            lemma_ecode_of(a, i);
            assert(ecode_of(f)[0] == Inst::Jump(cpos(a, k) as u32));
            assert(ecode_h(f, false) =~= ecode_h(f, true).update(0, Inst::Jump(cpos(a, k) as u32)));
            assert(wfill(a, k, n, lim2) =~= wfill(a, k, n, lim1).update(cpos(a, bb), Inst::Jump(cpos(a, k) as u32)));
        } else if bb < i {
            lemma_cpos_mono(a, bb + 1, i);
            lemma_esz(a, bb);
            assert(wfill(a, k, n, lim2) =~= wfill(a, k, n, lim1).update(cpos(a, bb), Inst::Jump(cpos(a, k) as u32)));
        }
    }
}

/// The code of the elements `rs` to `k`, a run of literal characters:
/// its first's, a `Char` alone or the literal table's next entry.
pub(super) proof fn lemma_run_code(a: Seq<GTok>, k: int, rs: int, m: int)
    requires
        0 <= rs <= m <= k < a.len(),
        !pchar(a, k),
        forall|i: int| rs <= i < k ==> #[trigger] pchar(a, i),
        rs == 0 || !pchar(a, rs - 1),
    ensures
        rs < m ==> wcode(a, k, m) == wcode(a, k, rs) + if k - rs == 1 {
            seq![Inst::Char(tok_char(a[rs]->P_0))]
        } else {
            seq![Inst::Literal(gnl(a, rs) as u32)]
        },
    decreases m,
{
    if rs < m {
        let i = m - 1;
        let f = facts(a, i);
        lemma_ecode_of(a, i);
        assert(pchar(a, i));
        assert(!hole(a, k, i));
        if i == rs {
            if k - rs == 1 {
                assert(!lit_start(a, i));
            } else {
                assert(pchar(a, i + 1));
            }
        } else {
            lemma_run_code(a, k, rs, i);
            assert(pchar(a, i - 1));
            assert(ecode_of(f) =~= Seq::<Inst>::empty());
        }
    }
}

// ---- The open groups ----

/// The open groups after the elements of `es` before `k`, read as the
/// completion `a`, their number `d`: the `x`th (the outer group first)
/// opens at `os[x]`, its last separator so far is `ls[x]` (its `(` or an
/// `|`), and its `|`s' holes are `hb[fh[x]..]`, up to the next group's.
/// A scan reaching the completion's `)`s names the group: the one at
/// `k + d - 1 - x` closes the `x`th.
pub(super) open spec fn lay_inv(es: Seq<GTok>, k: int, os: Seq<int>, ls: Seq<int>, hb: Seq<int>, fh: Seq<int>) -> bool {
    let d = os.len() as int;
    &&& 1 <= k <= es.len()
    &&& small(k, d as nat)
    &&& d >= 1 && ls.len() == d && fh.len() == d
    &&& os[0] == 0 && fh[0] == 0
    &&& fr_ok(es, k, os, ls)
    &&& opens_ok(es, k, os)
    &&& seps_ok(es, k, ls)
    &&& holes_ok(es, k, os, ls, hb, fh)
}

/// The open groups' frames: each `(` before its last separator, each
/// group's last separator before the next group's `(`, and the
/// completion's `)`s, innermost first, closing them.
#[verifier::opaque]
pub(super) open spec fn fr_ok(es: Seq<GTok>, k: int, os: Seq<int>, ls: Seq<int>) -> bool {
    let d = os.len() as int;
    let a = comp(es, k, os.len());
    &&& forall|x: int| 0 <= x < d ==> 0 <= #[trigger] os[x] <= ls[x] < k
    &&& forall|x: int| 0 < x < d ==> ls[x - 1] < #[trigger] os[x]
    &&& forall|x: int| 0 <= x < d ==> a[#[trigger] os[x]] is Open && gclose(a, os[x]) == k + d - 1 - x
    &&& forall|x: int| 0 <= x < d ==> (#[trigger] ls[x] == os[x] || a[ls[x]] is Bar) && nxt(a, ls[x]) == k + d - 1 - x
}

/// A `(` whose `)` is not read yet is an open group's: the completion's
/// `)` that closes it names which.
#[verifier::opaque]
pub(super) open spec fn opens_ok(es: Seq<GTok>, k: int, os: Seq<int>) -> bool {
    let d = os.len() as int;
    let a = comp(es, k, os.len());
    forall|i: int| 0 <= i < k && a[i] is Open && #[trigger] gclose(a, i) >= k ==> gclose(a, i) < k + d && i == os[k + d - 1
        - gclose(a, i)]
}

/// A separator whose next one is not read yet is an open group's last:
/// the completion's `)` that it reaches names which.
#[verifier::opaque]
pub(super) open spec fn seps_ok(es: Seq<GTok>, k: int, ls: Seq<int>) -> bool {
    let d = ls.len() as int;
    let a = comp(es, k, ls.len());
    forall|i: int| 0 <= i < k && (a[i] is Open || a[i] is Bar) && #[trigger] nxt(a, i) >= k ==> nxt(a, i) < k + d && i == ls[k
        + d - 1 - nxt(a, i)]
}

/// The holes: the `|`s of the open groups, in order, each group's from
/// its start in `fh`, and every hole among them.
pub(super) open spec fn holes_ok(es: Seq<GTok>, k: int, os: Seq<int>, ls: Seq<int>, hb: Seq<int>, fh: Seq<int>) -> bool {
    holes_cover(es, k, os, hb) && holes_list(es, k, os, ls, hb, fh)
}

/// Every hole is among `hb`.
#[verifier::opaque]
pub(super) open spec fn holes_cover(es: Seq<GTok>, k: int, os: Seq<int>, hb: Seq<int>) -> bool {
    let d = os.len() as int;
    let a = comp(es, k, os.len());
    forall|i: int| 0 <= i < k && #[trigger] hole(a, k, i) ==> gclose(a, i) < k + d && hb.contains(i)
}

/// `hb` is holes, in order, the `x`th group's from `fh[x]`.
#[verifier::opaque]
pub(super) open spec fn holes_list(es: Seq<GTok>, k: int, os: Seq<int>, ls: Seq<int>, hb: Seq<int>, fh: Seq<int>) -> bool {
    let d = os.len() as int;
    let a = comp(es, k, os.len());
    &&& forall|x: int| 0 <= x < d ==> 0 <= #[trigger] fh[x] <= hb.len()
    &&& forall|x: int| 0 < x < d ==> fh[x - 1] <= #[trigger] fh[x]
    &&& forall|h: int| 0 <= h < hb.len() ==> 0 <= #[trigger] hb[h] < k && hole(a, k, hb[h]) && hb[h] <= ls[d - 1]
    &&& forall|h1: int, h2: int| 0 <= h1 < h2 < hb.len() ==> #[trigger] hb[h1] < #[trigger] hb[h2]
    &&& forall|x: int, h: int| #![trigger fh[x], hb[h]] 0 <= x < d && fh[x] <= h < hb.len() ==> gclose(a, hb[h]) <= k + d - 1
        - x && os[x] < hb[h]
    &&& forall|x: int, h: int| #![trigger fh[x], hb[h]] 0 <= x < d && 0 <= h < fh[x] ==> gclose(a, hb[h]) > k + d - 1 - x
    &&& forall|x: int, h: int| #![trigger fh[x], hb[h]] 0 < x < d && 0 <= h < fh[x] ==> hb[h] <= ls[x - 1]
}

/// The open groups' `(`s and last separators, and the holes, are among
/// the elements read.
pub(super) proof fn lemma_lay_bounds(es: Seq<GTok>, k: int, os: Seq<int>, ls: Seq<int>, hb: Seq<int>, fh: Seq<int>)
    requires
        lay_inv(es, k, os, ls, hb, fh),
    ensures
        forall|x: int| 0 <= x < os.len() ==> 0 <= #[trigger] os[x] <= ls[x] < k,
        forall|h: int| 0 <= h < hb.len() ==> 0 <= #[trigger] hb[h] < k,
        forall|x: int| 0 <= x < os.len() ==> #[trigger] ls[x] == os[x] || comp(es, k, os.len())[ls[x]] is Bar,
        forall|x: int| 0 <= x < os.len() ==> comp(es, k, os.len())[#[trigger] os[x]] is Open && gclose(comp(es, k, os.len()), os[x])
            == k + os.len() - 1 - x,
        forall|h: int| 0 <= h < hb.len() ==> #[trigger] hb[h] <= ls[os.len() - 1],
        forall|x: int, h: int| #![trigger fh[x], hb[h]] 0 < x < os.len() && 0 <= h < fh[x] ==> hb[h] <= ls[x - 1],
        forall|x: int| 0 <= x < os.len() ==> 0 <= #[trigger] fh[x] <= hb.len(),
        forall|i: int| 0 <= i < k && #[trigger] hole(comp(es, k, os.len()), k, i) ==> gclose(comp(es, k, os.len()), i) < k
            + os.len(),
{
    reveal(fr_ok);
    reveal(holes_list);
    reveal(holes_cover);
}

/// After every element but the outer group's `)`, its completion is the
/// elements themselves.
pub(super) proof fn lemma_comp_last(es: Seq<GTok>)
    requires
        es.len() >= 1,
        es.last() == GTok::Close(false),
    ensures
        comp(es, es.len() - 1, 1) == es,
{
    lemma_comp(es, es.len() - 1, 1);
    assert(comp(es, es.len() - 1, 1) =~= es);
}

/// The capturing `(`s among the elements of a pattern read as one outer
/// group, but its `)`: the pattern's own.
pub(super) proof fn lemma_gnr_wrap(ps: Seq<GTok>, n: int)
    requires
        0 <= n <= ps.len(),
    ensures
        gnr(crate::compile::gseq::wrap(ps), n + 1) == cg_pcre2_syntax::subset::ncap(ps.subrange(0, n)),
    decreases n,
{
    let es = crate::compile::gseq::wrap(ps);
    if n > 0 {
        lemma_gnr_wrap(ps, n - 1);
        assert(es[n] == ps[n - 1]);
        assert(ps.subrange(0, n).drop_last() =~= ps.subrange(0, n - 1));
        assert(ps.subrange(0, n).last() == ps[n - 1]);
    } else {
        assert(gnr(es, 1) == gnr(es, 0) + 0);
        assert(ps.subrange(0, 0) =~= Seq::<GTok>::empty());
    }
}

/// How far the holes of the group a `)` at `k` closes are filled, the
/// first `h` of `hb`: below the next one's element, or all of them.
pub(super) open spec fn fill_lim(hb: Seq<int>, k: int, h: int) -> int {
    if 0 <= h < hb.len() {
        hb[h]
    } else {
        k
    }
}

/// Filling the holes from `lim1` to `lim2` changes nothing when no hole
/// of the group a `)` at `k` closes is there.
proof fn lemma_wfill_same(a: Seq<GTok>, k: int, n: int, lim1: int, lim2: int)
    requires
        0 <= n <= k,
        lim1 <= lim2,
        forall|i: int| 0 <= i < k && lim1 <= i < lim2 && hole(a, k, i) ==> #[trigger] gclose(a, i) > k,
    ensures
        wfill(a, k, n, lim1) == wfill(a, k, n, lim2),
    decreases n,
{
    if n > 0 {
        lemma_wfill_same(a, k, n - 1, lim1, lim2);
    }
}

/// None of the holes of the group a `)` at `k` closes filled is the code
/// as it was: they are all at or past its first, `hb[fh[d - 1]]`.
pub(super) proof fn lemma_fill_start(es: Seq<GTok>, k: int, os: Seq<int>, ls: Seq<int>, hb: Seq<int>, fh: Seq<int>)
    requires
        lay_inv(es, k, os, ls, hb, fh),
        k < es.len(),
    ensures
        wfill(comp(es, k, os.len()), k, k, fill_lim(hb, k, fh[os.len() - 1])) == wcode(comp(es, k, os.len()), k, k),
{
    reveal(holes_cover);
    reveal(holes_list);
    let d = os.len() as int;
    let a = comp(es, k, os.len());
    let f = fh[d - 1];
    lemma_wfill_ends(a, k, k);
    assert forall|i: int| 0 <= i < k && 0 <= i < fill_lim(hb, k, f) && hole(a, k, i) implies #[trigger] gclose(a, i) > k by {
        let h = choose|h: int| 0 <= h < hb.len() && hb[h] == i;
        if h >= f {
            assert(hb[f] <= hb[h]);
        }
    }
    lemma_wfill_same(a, k, k, 0, fill_lim(hb, k, f));
}

/// Filling the next hole, `hb[h]`, of the group a `)` at `k` closes: its
/// `Jump` goes to the code's end.
pub(super) proof fn lemma_fill_next(es: Seq<GTok>, k: int, os: Seq<int>, ls: Seq<int>, hb: Seq<int>, fh: Seq<int>, h: int)
    requires
        lay_inv(es, k, os, ls, hb, fh),
        k < es.len(),
        fh[os.len() - 1] <= h < hb.len(),
    ensures
        ({
            let a = comp(es, k, os.len());
            wfill(a, k, k, fill_lim(hb, k, h + 1)) == wfill(a, k, k, fill_lim(hb, k, h)).update(cpos(a, hb[h]), Inst::Jump(
                cpos(a, k) as u32,
            ))
        }),
        cpos(comp(es, k, os.len()), hb[h]) < cpos(comp(es, k, os.len()), k),
{
    reveal(holes_cover);
    reveal(holes_list);
    let d = os.len() as int;
    let a = comp(es, k, os.len());
    let f = fh[d - 1];
    let bb = hb[h];
    assert(gclose(a, bb) <= k + d - 1 - (d - 1));
    assert(hole(a, k, bb));
    assert forall|i: int| 0 <= i < k && fill_lim(hb, k, h) <= i < fill_lim(hb, k, h + 1) && i != bb && hole(a, k, i) implies #[trigger] gclose(
        a,
        i,
    ) > k by {
        let h2 = choose|h2: int| 0 <= h2 < hb.len() && hb[h2] == i;
        if gclose(a, i) == k {
            if h2 < f {
                assert(gclose(a, hb[h2]) > k + d - 1 - (d - 1));
            }
            if h2 < h {
                assert(hb[h2] < hb[h]);
            }
            if h2 > h {
                assert(hb[h + 1] <= hb[h2]);
            }
        }
    }
    lemma_wfill_step(a, k, k, fill_lim(hb, k, h), fill_lim(hb, k, h + 1), bb);
    lemma_esz(a, bb);
    lemma_cpos_mono(a, bb, k);
}

/// An outer open group's last separator is before every inner one's `(`.
pub(super) proof fn lemma_frames_order(es: Seq<GTok>, k: int, os: Seq<int>, ls: Seq<int>, hb: Seq<int>, fh: Seq<int>)
    requires
        lay_inv(es, k, os, ls, hb, fh),
    ensures
        forall|x: int, y: int| 0 <= x < y < os.len() ==> #[trigger] ls[x] < #[trigger] os[y],
{
    reveal(fr_ok);
    assert forall|x: int, y: int| 0 <= x < y < os.len() implies #[trigger] ls[x] < #[trigger] os[y] by {
        lemma_frames_order_at(os, ls, x, y);
    }
}

/// [`lemma_frames_order`] for one pair, by the frames between.
proof fn lemma_frames_order_at(os: Seq<int>, ls: Seq<int>, x: int, y: int)
    requires
        0 <= x < y < os.len(),
        ls.len() == os.len(),
        forall|z: int| 0 <= z < os.len() ==> #[trigger] os[z] <= ls[z],
        forall|z: int| 0 < z < os.len() ==> ls[z - 1] < #[trigger] os[z],
    ensures
        ls[x] < os[y],
    decreases y - x,
{
    assert(ls[y - 1] < os[y]);
    if x < y - 1 {
        lemma_frames_order_at(os, ls, x, y - 1);
        assert(os[y - 1] <= ls[y - 1]);
    }
}

/// The open groups say who an `|` at `k` gives a next alternative: the
/// innermost open group's last separator.
pub(super) proof fn lemma_inv_bar_at(es: Seq<GTok>, k: int, os: Seq<int>, ls: Seq<int>, hb: Seq<int>, fh: Seq<int>)
    requires
        lay_inv(es, k, os, ls, hb, fh),
        k < es.len(),
        es[k] is Bar,
    ensures
        bar_at(es, k, os.len(), ls[os.len() - 1]),
{
    let d = os.len() as int;
    let a = comp(es, k, d as nat);
    let l = ls[d - 1];
    lemma_comp(es, k, d as nat);
    reveal(fr_ok);
    reveal(seps_ok);
    reveal(holes_cover);
    reveal(holes_list);
    assert(a[l] is Open || a[l] is Bar) by {
        assert(l == os[d - 1] || a[l] is Bar);
    }
    assert forall|i: int| 0 <= i < k && i != l && (a[i] is Open || a[i] is Bar) implies #[trigger] nxt(a, i) != k by {
        if nxt(a, i) == k {
            assert(i == ls[k + d - 1 - nxt(a, i)]);
        }
    }
    assert forall|i: int| 0 <= i < k && #[trigger] hole(a, k, i) implies i <= l by {
        let h = choose|h: int| 0 <= h < hb.len() && hb[h] == i;
        assert(hb[h] <= ls[d - 1]);
    }
}

/// The open groups say whose `)?` is at `k`: the innermost open
/// group's, and every hole but its own is before its `(`.
pub(super) proof fn lemma_inv_opt_at(es: Seq<GTok>, k: int, os: Seq<int>, ls: Seq<int>, hb: Seq<int>, fh: Seq<int>)
    requires
        lay_inv(es, k, os, ls, hb, fh),
        k < es.len(),
        es[k] == GTok::Close(true),
        os.len() >= 2,
    ensures
        opt_at(es, k, os.len(), os[os.len() - 1]),
{
    let d = os.len() as int;
    let a = comp(es, k, d as nat);
    let o = os[d - 1];
    lemma_comp(es, k, d as nat);
    reveal(fr_ok);
    reveal(opens_ok);
    reveal(holes_cover);
    reveal(holes_list);
    assert forall|i: int| 0 <= i < k && i != o && a[i] is Open implies #[trigger] gclose(a, i) != k by {
        if gclose(a, i) == k {
            assert(i == os[k + d - 1 - gclose(a, i)]);
        }
    }
    assert forall|i: int| 0 <= i < k && #[trigger] hole(a, k + 1, i) implies i < o by {
        assert(hole(a, k, i));
        let h = choose|h: int| 0 <= h < hb.len() && hb[h] == i;
        if h >= fh[d - 1] {
            assert(gclose(a, hb[h]) <= k + d - 1 - (d - 1));
        }
        assert(hb[h] <= ls[d - 2]);
        assert(ls[d - 2] < os[d - 1]);
    }
}

/// How the completion after element `k` (`d2` groups open) reads to the
/// scans from before `k` against the one before it (`d`): the elements
/// before `k` as they were, and every scan's stop [`shift`]ed.
pub(super) open spec fn rel(es: Seq<GTok>, k: int, d: nat, d2: nat, dn: int, keep: bool, dc: int) -> bool {
    let a = comp(es, k, d);
    let b = comp(es, k + 1, d2);
    forall|i: int| #![trigger b[i]] #![trigger gclose(b, i)] #![trigger nxt(b, i)] 0 <= i < k ==> b[i] == a[i] && gclose(b, i)
        == shift(gclose(a, i), k, dc, false) && nxt(b, i) == shift(nxt(a, i), k, dn, keep)
}

/// [`rel`] after a piece or an anchor.
pub(super) proof fn lemma_rel_piece(es: Seq<GTok>, k: int, d: nat)
    requires
        0 <= k < es.len(),
        d >= 1,
        es[k] is P || es[k] is A,
    ensures
        rel(es, k, d, d, 1, false, 1),
{
    lemma_comp(es, k, d);
    lemma_comp(es, k + 1, d);
    assert forall|i: int| 0 <= i < k implies #[trigger] comp(es, k + 1, d)[i] == comp(es, k, d)[i] && gclose(comp(es, k + 1, d), i)
        == shift(gclose(comp(es, k, d), i), k, 1, false) && nxt(comp(es, k + 1, d), i) == shift(nxt(comp(es, k, d), i), k, 1, false) by {
        lemma_comp_piece(es, k, d, i + 1, 0);
    }
}

/// [`rel`] after a `(`.
pub(super) proof fn lemma_rel_open(es: Seq<GTok>, k: int, d: nat)
    requires
        0 <= k < es.len(),
        d >= 1,
        es[k] is Open,
    ensures
        rel(es, k, d, d + 1, 2, false, 2),
{
    lemma_comp(es, k, d);
    lemma_comp(es, k + 1, d + 1);
    assert forall|i: int| 0 <= i < k implies #[trigger] comp(es, k + 1, d + 1)[i] == comp(es, k, d)[i] && gclose(
        comp(es, k + 1, d + 1),
        i,
    ) == shift(gclose(comp(es, k, d), i), k, 2, false) && nxt(comp(es, k + 1, d + 1), i) == shift(nxt(comp(es, k, d), i), k, 2, false) by {
        lemma_comp_open(es, k, d, i + 1, 0);
    }
}

/// [`rel`] after an `|`.
pub(super) proof fn lemma_rel_bar(es: Seq<GTok>, k: int, d: nat)
    requires
        0 <= k < es.len(),
        d >= 1,
        es[k] is Bar,
    ensures
        rel(es, k, d, d, 1, true, 1),
{
    lemma_comp(es, k, d);
    lemma_comp(es, k + 1, d);
    assert forall|i: int| 0 <= i < k implies #[trigger] comp(es, k + 1, d)[i] == comp(es, k, d)[i] && gclose(comp(es, k + 1, d), i)
        == shift(gclose(comp(es, k, d), i), k, 1, false) && nxt(comp(es, k + 1, d), i) == shift(nxt(comp(es, k, d), i), k, 1, true) by {
        lemma_comp_bar(es, k, d, i + 1, 0);
    }
}

/// [`rel`] after a `)`.
pub(super) proof fn lemma_rel_close(es: Seq<GTok>, k: int, d: nat)
    requires
        0 <= k < es.len(),
        d >= 1,
        es[k] is Close,
    ensures
        rel(es, k, d, (d - 1) as nat, 0, false, 0),
{
    lemma_comp(es, k, d);
    lemma_comp(es, k + 1, (d - 1) as nat);
    assert forall|i: int| 0 <= i < k implies #[trigger] comp(es, k + 1, (d - 1) as nat)[i] == comp(es, k, d)[i] && gclose(
        comp(es, k + 1, (d - 1) as nat),
        i,
    ) == shift(gclose(comp(es, k, d), i), k, 0, false) && nxt(comp(es, k + 1, (d - 1) as nat), i) == shift(
        nxt(comp(es, k, d), i),
        k,
        0,
        false,
    ) by {
        lemma_comp_close(es, k, d, i + 1, 0);
    }
}

/// After any element, a `(` whose `)` is not read yet is still named by
/// its `)`: the `)`s move as many places as there are groups more or
/// fewer, and a `(` read at `k` is the new innermost group's.
#[verifier::spinoff_prover]
pub(super) proof fn lemma_opens_step(es: Seq<GTok>, k: int, os: Seq<int>, os2: Seq<int>, dn: int, keep: bool, dc: int)
    requires
        1 <= k < es.len(),
        os.len() >= 1,
        0 <= dc,
        os2.len() == os.len() + dc - 1,
        rel(es, k, os.len(), os2.len(), dn, keep, dc),
        opens_ok(es, k, os),
        forall|x: int| 0 <= x < os.len() && x < os2.len() ==> #[trigger] os2[x] == os[x],
        es[k] is Open ==> os2.len() == os.len() + 1 && os2[os.len() as int] == k && gclose(comp(es, k + 1, os2.len()), k) == k + 1,
        comp(es, k + 1, os2.len())[k] == es[k],
    ensures
        opens_ok(es, k + 1, os2),
{
    reveal(opens_ok);
    let d = os.len() as int;
    let d2 = os2.len() as int;
    let a = comp(es, k, os.len());
    let b = comp(es, k + 1, os2.len());
    assert forall|i: int| 0 <= i < k + 1 && b[i] is Open && #[trigger] gclose(b, i) >= k + 1 implies gclose(b, i) < k + 1 + d2
        && i == os2[k + 1 + d2 - 1 - gclose(b, i)] by {
        if i < k {
            let g = gclose(a, i);
            assert(b[i] == a[i]);
            assert(g >= k);
            assert(i == os[k + d - 1 - g]);
            assert(os2[k + d - 1 - g] == os[k + d - 1 - g]);
        }
    }
}

/// After any element, a separator whose next one is not read yet is
/// still named by the `)` it reaches; an `|` makes the innermost group's
/// last separator one whose next is read, and an `|` or `(` read at `k`
/// is the new last separator of its group.
#[verifier::spinoff_prover]
pub(super) proof fn lemma_seps_step(es: Seq<GTok>, k: int, ls: Seq<int>, ls2: Seq<int>, dn: int, keep: bool, dc: int)
    requires
        1 <= k < es.len(),
        ls.len() >= 1,
        0 <= dn,
        keep ==> dn == 1,
        ls2.len() == ls.len() + dn - 1,
        rel(es, k, ls.len(), ls2.len(), dn, keep, dc),
        seps_ok(es, k, ls),
        forall|x: int| 0 <= x < ls.len() && x < ls2.len() && !(keep && x == ls.len() - 1) ==> #[trigger] ls2[x] == ls[x],
        es[k] is Open || es[k] is Bar ==> ls2.len() >= 1 && ls2[ls2.len() - 1] == k && nxt(comp(es, k + 1, ls2.len()), k) == k + 1,
        comp(es, k + 1, ls2.len())[k] == es[k],
    ensures
        seps_ok(es, k + 1, ls2),
{
    reveal(seps_ok);
    let d = ls.len() as int;
    let d2 = ls2.len() as int;
    let a = comp(es, k, ls.len());
    let b = comp(es, k + 1, ls2.len());
    assert forall|i: int| 0 <= i < k + 1 && (b[i] is Open || b[i] is Bar) && #[trigger] nxt(b, i) >= k + 1 implies nxt(b, i) < k
        + 1 + d2 && i == ls2[k + 1 + d2 - 1 - nxt(b, i)] by {
        if i < k {
            let g = nxt(a, i);
            assert(b[i] == a[i]);
            assert(nxt(b, i) == shift(g, k, dn, keep));
            assert(g > k || (g == k && !keep));
            assert(i == ls[k + d - 1 - g]);
            lemma_seps_index(ls, ls2, k, g, dn, keep, i);
        }
    }
}

/// [`lemma_seps_step`]'s index arithmetic for a separator before `k`
/// whose next is `g`, on its own so its query carries no layout facts:
/// shifted by `dn`, it names the same entry, which `ls2` keeps.
proof fn lemma_seps_index(ls: Seq<int>, ls2: Seq<int>, k: int, g: int, dn: int, keep: bool, i: int)
    requires
        ls.len() >= 1,
        0 <= dn,
        keep ==> dn == 1,
        ls2.len() == ls.len() + dn - 1,
        forall|x: int| 0 <= x < ls.len() && x < ls2.len() && !(keep && x == ls.len() - 1) ==> #[trigger] ls2[x] == ls[x],
        g > k || (g == k && !keep),
        shift(g, k, dn, keep) >= k + 1,
        g < k + ls.len(),
        i == ls[k + ls.len() - 1 - g],
    ensures
        shift(g, k, dn, keep) == g + dn,
        g + dn < k + 1 + ls2.len(),
        i == ls2[k + 1 + ls2.len() - 1 - (g + dn)],
{
    let d = ls.len() as int;
    let x = k + d - 1 - g;
    assert(k + 1 + ls2.len() - 1 - (g + dn) == x);
    if keep {
        assert(x < d - 1);
    }
    assert(ls2[x] == ls[x]);
}

/// The frames after a piece or an anchor: as they were, their `)`s one
/// on.
proof fn lemma_fr_piece(es: Seq<GTok>, k: int, os: Seq<int>, ls: Seq<int>)
    requires
        1 <= k < es.len(),
        os.len() >= 1,
        rel(es, k, os.len(), os.len(), 1, false, 1),
        fr_ok(es, k, os, ls),
    ensures
        fr_ok(es, k + 1, os, ls),
{
    reveal(fr_ok);
}

/// The holes after a piece or an anchor: as they were.
proof fn lemma_holes_piece(es: Seq<GTok>, k: int, os: Seq<int>, ls: Seq<int>, hb: Seq<int>, fh: Seq<int>)
    requires
        1 <= k < es.len(),
        os.len() >= 1,
        ls.len() == os.len(),
        rel(es, k, os.len(), os.len(), 1, false, 1),
        holes_ok(es, k, os, ls, hb, fh),
        !(es[k] is Bar),
        comp(es, k + 1, os.len())[k] == es[k],
    ensures
        holes_ok(es, k + 1, os, ls, hb, fh),
{
    reveal(holes_cover);
    reveal(holes_list);
    let d = os.len();
    let a = comp(es, k, d);
    let b = comp(es, k + 1, d);
    lemma_comp(es, k + 1, d);
    assert forall|i: int| 0 <= i < k + 1 && #[trigger] hole(b, k + 1, i) implies gclose(b, i) < k + 1 + d && hb.contains(i) by {
        if i == k {
            assert(b[k] == es[k]);
        }
        assert(i < k);
        assert(b[i] == a[i]);
        let g = gclose(a, i);
        assert(gclose(b, i) == shift(g, k, 1, false));
        assert(g >= k);
        assert(hole(a, k, i));
    }
    assert forall|h: int| 0 <= h < hb.len() implies 0 <= #[trigger] hb[h] < k + 1 && hole(b, k + 1, hb[h]) && hb[h] <= ls[d - 1] by {
        assert(b[hb[h]] == a[hb[h]]);
        assert(gclose(b, hb[h]) == shift(gclose(a, hb[h]), k, 1, false));
    }
}

/// After a piece or an anchor, the open groups are as they were.
pub(super) proof fn lemma_inv_piece(es: Seq<GTok>, k: int, os: Seq<int>, ls: Seq<int>, hb: Seq<int>, fh: Seq<int>)
    requires
        lay_inv(es, k, os, ls, hb, fh),
        k < es.len(),
        es[k] is P || es[k] is A,
        small(k + 1, os.len()),
    ensures
        lay_inv(es, k + 1, os, ls, hb, fh),
{
    lemma_comp(es, k + 1, os.len());
    lemma_rel_piece(es, k, os.len());
    lemma_fr_piece(es, k, os, ls);
    lemma_opens_step(es, k, os, os, 1, false, 1);
    lemma_seps_step(es, k, ls, ls, 1, false, 1);
    lemma_holes_piece(es, k, os, ls, hb, fh);
}

/// The open groups' frames after a `(`: those before, their `)`s two on,
/// then its own, whose `)` and next separator are the completion's
/// first `)`.
proof fn lemma_fr_open(es: Seq<GTok>, k: int, os: Seq<int>, ls: Seq<int>)
    requires
        1 <= k < es.len(),
        os.len() >= 1,
        ls.len() == os.len(),
        es[k] is Open,
        rel(es, k, os.len(), os.len() + 1, 2, false, 2),
        fr_ok(es, k, os, ls),
    ensures
        fr_ok(es, k + 1, os.push(k), ls.push(k)),
        gclose(comp(es, k + 1, os.len() + 1), k) == k + 1,
        nxt(comp(es, k + 1, os.len() + 1), k) == k + 1,
{
    reveal(fr_ok);
    let d = os.len() as int;
    let b = comp(es, k + 1, (d + 1) as nat);
    let os2 = os.push(k);
    let ls2 = ls.push(k);
    lemma_comp(es, k + 1, (d + 1) as nat);
    lemma_scan_step(b, k + 1, 0);
    assert(gclose(b, k) == k + 1 && nxt(b, k) == k + 1);
    assert forall|x: int| 0 <= x < d + 1 implies b[#[trigger] os2[x]] is Open && gclose(b, os2[x]) == k + 1 + (d + 1) - 1 - x by {
        if x < d {
            assert(os2[x] == os[x]);
        }
    }
    assert forall|x: int| 0 <= x < d + 1 implies (#[trigger] ls2[x] == os2[x] || b[ls2[x]] is Bar) && nxt(b, ls2[x]) == k + 1
        + (d + 1) - 1 - x by {
        if x < d {
            assert(ls2[x] == ls[x] && os2[x] == os[x]);
        }
    }
    assert forall|x: int| 0 <= x < d + 1 implies 0 <= #[trigger] os2[x] <= ls2[x] < k + 1 by {
        if x < d {
            assert(ls2[x] == ls[x] && os2[x] == os[x]);
        }
    }
    assert forall|x: int| 0 < x < d + 1 implies ls2[x - 1] < #[trigger] os2[x] by {
        assert(ls2[x - 1] == ls[x - 1]);
        if x < d {
            assert(os2[x] == os[x]);
        }
    }
}

/// After a `(`, its group is the innermost open one: its last separator
/// so far is itself, and it has no holes yet.
pub(super) proof fn lemma_inv_open(es: Seq<GTok>, k: int, os: Seq<int>, ls: Seq<int>, hb: Seq<int>, fh: Seq<int>)
    requires
        lay_inv(es, k, os, ls, hb, fh),
        k < es.len(),
        es[k] is Open,
        small(k + 1, os.len() + 1),
    ensures
        lay_inv(es, k + 1, os.push(k), ls.push(k), hb, fh.push(hb.len() as int)),
{
    lemma_comp(es, k + 1, os.len() + 1);
    lemma_rel_open(es, k, os.len());
    lemma_fr_open(es, k, os, ls);
    lemma_opens_step(es, k, os, os.push(k), 2, false, 2);
    lemma_seps_step(es, k, ls, ls.push(k), 2, false, 2);
    lemma_holes_open(es, k, os, ls, hb, fh);
}

/// The holes after a `(`: as they were, and none of its own yet.
#[verifier::spinoff_prover]
proof fn lemma_holes_open(es: Seq<GTok>, k: int, os: Seq<int>, ls: Seq<int>, hb: Seq<int>, fh: Seq<int>)
    requires
        1 <= k < es.len(),
        os.len() >= 1,
        ls.len() == os.len(),
        fh.len() == os.len(),
        es[k] is Open,
        rel(es, k, os.len(), os.len() + 1, 2, false, 2),
        holes_ok(es, k, os, ls, hb, fh),
    ensures
        holes_ok(es, k + 1, os.push(k), ls.push(k), hb, fh.push(hb.len() as int)),
{
    reveal(holes_cover);
    reveal(holes_list);
    let d = os.len() as int;
    let a = comp(es, k, d as nat);
    let b = comp(es, k + 1, (d + 1) as nat);
    let os2 = os.push(k);
    let ls2 = ls.push(k);
    let fh2 = fh.push(hb.len() as int);
    lemma_comp(es, k, d as nat);
    lemma_comp(es, k + 1, (d + 1) as nat);
    assert forall|i: int| 0 <= i < k + 1 && #[trigger] hole(b, k + 1, i) implies gclose(b, i) < k + 1 + (d + 1) && hb.contains(
        i,
    ) by {
        assert(i < k);
        assert(b[i] == a[i]);
        assert(hole(a, k, i));
    }
    assert forall|x: int| 0 <= x < d + 1 implies 0 <= #[trigger] fh2[x] <= hb.len() by {
        if x < d {
            assert(fh2[x] == fh[x]);
        }
    }
    assert forall|x: int| 0 < x < d + 1 implies fh2[x - 1] <= #[trigger] fh2[x] by {
        assert(fh2[x - 1] == fh[x - 1]);
        if x < d {
            assert(fh2[x] == fh[x]);
        }
    }
    assert forall|h: int| 0 <= h < hb.len() implies 0 <= #[trigger] hb[h] < k + 1 && hole(b, k + 1, hb[h]) && hb[h] <= ls2[d] by {
        assert(b[hb[h]] == a[hb[h]]);
        assert(hb[h] <= ls[d - 1]);
    }
    assert forall|h: int| 0 <= h < hb.len() implies 0 <= #[trigger] hb[h] < k + 1 && hole(b, k + 1, hb[h]) && hb[h] <= ls2[d] by {
        assert(hb[h] <= ls[d - 1]);
    }
    assert forall|x: int, h: int| #![trigger fh2[x], hb[h]] 0 <= x < d + 1 && fh2[x] <= h < hb.len() implies gclose(b, hb[h])
        <= k + 1 + (d + 1) - 1 - x && os2[x] < hb[h] by {
        assert(x < d);
        assert(fh2[x] == fh[x] && os2[x] == os[x]);
    }
    assert forall|x: int, h: int| #![trigger fh2[x], hb[h]] 0 <= x < d + 1 && 0 <= h < fh2[x] implies gclose(b, hb[h]) > k + 1 + (
    d + 1) - 1 - x by {
        if x < d {
            assert(fh2[x] == fh[x]);
        } else {
            assert(gclose(a, hb[h]) <= k + d - 1);
        }
    }
    assert forall|x: int, h: int| #![trigger fh2[x], hb[h]] 0 < x < d + 1 && 0 <= h < fh2[x] implies hb[h] <= ls2[x - 1] by {
        if x < d {
            assert(fh2[x] == fh[x] && ls2[x - 1] == ls[x - 1]);
        } else {
            assert(hb[h] <= ls[d - 1]);
        }
    }
}

/// The open groups' frames after an `|`: as they were, their `)`s one
/// on, the innermost group's last separator the `|`.
proof fn lemma_fr_bar(es: Seq<GTok>, k: int, os: Seq<int>, ls: Seq<int>)
    requires
        1 <= k < es.len(),
        os.len() >= 1,
        ls.len() == os.len(),
        es[k] is Bar,
        rel(es, k, os.len(), os.len(), 1, true, 1),
        fr_ok(es, k, os, ls),
    ensures
        fr_ok(es, k + 1, os, ls.update(os.len() - 1, k)),
        gclose(comp(es, k + 1, os.len()), k) == k + 1,
        nxt(comp(es, k + 1, os.len()), k) == k + 1,
{
    reveal(fr_ok);
    let d = os.len() as int;
    let b = comp(es, k + 1, d as nat);
    let ls2 = ls.update(d - 1, k);
    lemma_comp(es, k + 1, d as nat);
    lemma_scan_step(b, k + 1, 0);
    assert(gclose(b, k) == k + 1 && nxt(b, k) == k + 1);
    assert forall|x: int| 0 <= x < d implies b[#[trigger] os[x]] is Open && gclose(b, os[x]) == k + 1 + d - 1 - x by {}
    assert forall|x: int| 0 <= x < d implies (#[trigger] ls2[x] == os[x] || b[ls2[x]] is Bar) && nxt(b, ls2[x]) == k + 1 + d - 1
        - x by {
        if x < d - 1 {
            assert(ls2[x] == ls[x]);
        }
    }
    assert forall|x: int| 0 <= x < d implies 0 <= #[trigger] os[x] <= ls2[x] < k + 1 by {
        if x < d - 1 {
            assert(ls2[x] == ls[x]);
        }
    }
    assert forall|x: int| 0 < x < d implies ls2[x - 1] < #[trigger] os[x] by {
        assert(ls2[x - 1] == ls[x - 1]);
    }
}

/// After an `|`, it is its group's last separator, and its `Jump` a
/// hole of that group.
pub(super) proof fn lemma_inv_bar(es: Seq<GTok>, k: int, os: Seq<int>, ls: Seq<int>, hb: Seq<int>, fh: Seq<int>)
    requires
        lay_inv(es, k, os, ls, hb, fh),
        k < es.len(),
        es[k] is Bar,
        small(k + 1, os.len()),
    ensures
        lay_inv(es, k + 1, os, ls.update(os.len() - 1, k), hb.push(k), fh),
{
    lemma_comp(es, k + 1, os.len());
    lemma_rel_bar(es, k, os.len());
    lemma_fr_bar(es, k, os, ls);
    lemma_opens_step(es, k, os, os, 1, true, 1);
    lemma_seps_step(es, k, ls, ls.update(os.len() - 1, k), 1, true, 1);
    lemma_holes_bar(es, k, os, ls, hb, fh);
}

/// The holes after an `|`: as they were, and its own, the innermost
/// group's last.
#[verifier::spinoff_prover]
proof fn lemma_holes_bar(es: Seq<GTok>, k: int, os: Seq<int>, ls: Seq<int>, hb: Seq<int>, fh: Seq<int>)
    requires
        1 <= k < es.len(),
        os.len() >= 1,
        ls.len() == os.len(),
        fh.len() == os.len(),
        es[k] is Bar,
        rel(es, k, os.len(), os.len(), 1, true, 1),
        fr_ok(es, k, os, ls),
        holes_ok(es, k, os, ls, hb, fh),
    ensures
        holes_ok(es, k + 1, os, ls.update(os.len() - 1, k), hb.push(k), fh),
{
    reveal(holes_cover);
    reveal(holes_list);
    let d = os.len() as int;
    let a = comp(es, k, d as nat);
    let b = comp(es, k + 1, d as nat);
    let ls2 = ls.update(d - 1, k);
    let hb2 = hb.push(k);
    lemma_comp(es, k, d as nat);
    lemma_comp(es, k + 1, d as nat);
    lemma_fr_bar(es, k, os, ls);
    reveal(fr_ok);
    lemma_scan_step(b, k + 1, 0);
    assert forall|i: int| 0 <= i < k + 1 && #[trigger] hole(b, k + 1, i) implies gclose(b, i) < k + 1 + d && hb2.contains(i) by {
        if i < k {
            assert(hole(a, k, i));
            let h = choose|h: int| 0 <= h < hb.len() && hb[h] == i;
            assert(hb2[h] == i);
        } else {
            assert(hb2[hb.len() as int] == k);
        }
    }
    assert forall|h: int| 0 <= h < hb2.len() implies 0 <= #[trigger] hb2[h] < k + 1 && hole(b, k + 1, hb2[h]) && hb2[h] <= ls2[d
        - 1] by {
        if h < hb.len() {
            assert(hb2[h] == hb[h]);
        }
    }
    assert forall|h1: int, h2: int| 0 <= h1 < h2 < hb2.len() implies #[trigger] hb2[h1] < #[trigger] hb2[h2] by {
        if h2 < hb.len() {
            assert(hb2[h1] == hb[h1] && hb2[h2] == hb[h2]);
        } else {
            assert(hb2[h1] == hb[h1]);
        }
    }
    assert forall|x: int, h: int| #![trigger fh[x], hb2[h]] 0 <= x < d && fh[x] <= h < hb2.len() implies gclose(b, hb2[h]) <= k
        + 1 + d - 1 - x && os[x] < hb2[h] by {
        if h < hb.len() {
            assert(hb2[h] == hb[h]);
        }
    }
    assert forall|x: int, h: int| #![trigger fh[x], hb2[h]] 0 <= x < d && 0 <= h < fh[x] implies gclose(b, hb2[h]) > k + 1 + d
        - 1 - x by {
        assert(hb2[h] == hb[h]);
    }
    assert forall|x: int, h: int| #![trigger fh[x], hb2[h]] 0 < x < d && 0 <= h < fh[x] implies hb2[h] <= ls2[x - 1] by {
        assert(hb2[h] == hb[h]);
        if x - 1 == d - 1 {
            assert(false);
        }
        assert(ls2[x - 1] == ls[x - 1]);
    }
}

/// The open groups' frames after a `)`: those around the group it
/// closes, as they were.
#[verifier::spinoff_prover]
proof fn lemma_fr_close(es: Seq<GTok>, k: int, os: Seq<int>, ls: Seq<int>)
    requires
        1 <= k < es.len(),
        os.len() >= 2,
        ls.len() == os.len(),
        es[k] is Close,
        rel(es, k, os.len(), (os.len() - 1) as nat, 0, false, 0),
        fr_ok(es, k, os, ls),
    ensures
        fr_ok(es, k + 1, os.drop_last(), ls.drop_last()),
{
    reveal(fr_ok);
    let d = os.len() as int;
    let os2 = os.drop_last();
    let ls2 = ls.drop_last();
    assert(os2.len() == (os.len() - 1) as nat && ls2.len() == os2.len());
    let b = comp(es, k + 1, os2.len());
    assert forall|x: int| 0 <= x < d - 1 implies b[#[trigger] os2[x]] is Open && gclose(b, os2[x]) == k + 1 + (d - 1) - 1 - x by {
        assert(os2[x] == os[x]);
    }
    assert forall|x: int| 0 <= x < d - 1 implies (#[trigger] ls2[x] == os2[x] || b[ls2[x]] is Bar) && nxt(b, ls2[x]) == k + 1 + (
    d - 1) - 1 - x by {
        assert(ls2[x] == ls[x] && os2[x] == os[x]);
    }
    assert forall|x: int| 0 <= x < d - 1 implies 0 <= #[trigger] os2[x] <= ls2[x] < k + 1 by {
        assert(ls2[x] == ls[x] && os2[x] == os[x]);
    }
    assert forall|x: int| 0 < x < d - 1 implies ls2[x - 1] < #[trigger] os2[x] by {
        assert(ls2[x - 1] == ls[x - 1] && os2[x] == os[x]);
    }
}

/// After a `)` (plain or `?`), its group is closed: the innermost open
/// group's frame and holes go, and its holes were those whose `)` is at
/// `k`.
pub(super) proof fn lemma_inv_close(es: Seq<GTok>, k: int, os: Seq<int>, ls: Seq<int>, hb: Seq<int>, fh: Seq<int>)
    requires
        lay_inv(es, k, os, ls, hb, fh),
        k < es.len(),
        es[k] is Close,
        os.len() >= 2,
    ensures
        lay_inv(es, k + 1, os.drop_last(), ls.drop_last(), hb.subrange(0, fh[os.len() - 1]), fh.drop_last()),
        forall|h: int| fh[os.len() - 1] <= h < hb.len() ==> gclose(comp(es, k, os.len()), #[trigger] hb[h]) == k,
        0 <= fh[os.len() - 1] <= hb.len(),
{
    lemma_comp(es, k + 1, (os.len() - 1) as nat);
    lemma_rel_close(es, k, os.len());
    lemma_fr_close(es, k, os, ls);
    lemma_opens_step(es, k, os, os.drop_last(), 0, false, 0);
    lemma_seps_step(es, k, ls, ls.drop_last(), 0, false, 0);
    lemma_holes_close(es, k, os, ls, hb, fh);
}

/// The holes after a `)`: the group's own are gone, the `|`s whose `)`
/// is at `k`.
#[verifier::spinoff_prover]
proof fn lemma_holes_close(es: Seq<GTok>, k: int, os: Seq<int>, ls: Seq<int>, hb: Seq<int>, fh: Seq<int>)
    requires
        1 <= k < es.len(),
        os.len() >= 2,
        ls.len() == os.len(),
        fh.len() == os.len(),
        es[k] is Close,
        rel(es, k, os.len(), (os.len() - 1) as nat, 0, false, 0),
        holes_ok(es, k, os, ls, hb, fh),
    ensures
        holes_ok(es, k + 1, os.drop_last(), ls.drop_last(), hb.subrange(0, fh[os.len() - 1]), fh.drop_last()),
        forall|h: int| fh[os.len() - 1] <= h < hb.len() ==> gclose(comp(es, k, os.len()), #[trigger] hb[h]) == k,
        0 <= fh[os.len() - 1] <= hb.len(),
{
    lemma_holes_close_cover(es, k, os, ls, hb, fh);
    reveal(holes_list);
    let d = os.len() as int;
    let os2 = os.drop_last();
    let ls2 = ls.drop_last();
    let fh2 = fh.drop_last();
    assert(os2.len() == (os.len() - 1) as nat && ls2.len() == os2.len() && fh2.len() == os2.len());
    let a = comp(es, k, os.len());
    let b = comp(es, k + 1, os2.len());
    let f = fh[d - 1];
    let hb2 = hb.subrange(0, f);
    lemma_comp(es, k, os.len());
    lemma_comp(es, k + 1, os2.len());
    assert forall|h: int| f <= h < hb.len() implies gclose(a, #[trigger] hb[h]) == k by {
        assert(gclose(a, hb[h]) <= k + d - 1 - (d - 1));
    }
    assert forall|x: int| 0 <= x < d - 1 implies 0 <= #[trigger] fh2[x] <= hb2.len() by {
        assert(fh2[x] == fh[x]);
        if x + 1 < d {
            assert(fh[x] <= fh[x + 1]);
        }
        lemma_fh_mono(fh, x, d - 1);
    }
    lemma_holes_close_rest(es, k, os, ls, hb, fh);
}

/// [`lemma_holes_close`]'s holes that stay: each is still a hole of a
/// group around the one closed, and the frames' hole lists are as they
/// were.
#[verifier::spinoff_prover]
proof fn lemma_holes_close_rest(es: Seq<GTok>, k: int, os: Seq<int>, ls: Seq<int>, hb: Seq<int>, fh: Seq<int>)
    requires
        1 <= k < es.len(),
        os.len() >= 2,
        ls.len() == os.len(),
        fh.len() == os.len(),
        es[k] is Close,
        rel(es, k, os.len(), (os.len() - 1) as nat, 0, false, 0),
        holes_ok(es, k, os, ls, hb, fh),
    ensures
        ({
            let d = os.len() as int;
            let os2 = os.drop_last();
            let ls2 = ls.drop_last();
            let fh2 = fh.drop_last();
            let b = comp(es, k + 1, os2.len());
            let hb2 = hb.subrange(0, fh[d - 1]);
            &&& forall|h: int| 0 <= h < hb2.len() ==> 0 <= #[trigger] hb2[h] < k + 1 && hole(b, k + 1, hb2[h]) && hb2[h] <= ls2[d - 2]
            &&& forall|x: int, h: int| #![trigger fh2[x], hb2[h]] 0 <= x < d - 1 && fh2[x] <= h < hb2.len() ==> gclose(b, hb2[h])
                <= k + 1 + (d - 1) - 1 - x && os2[x] < hb2[h]
            &&& forall|x: int, h: int| #![trigger fh2[x], hb2[h]] 0 <= x < d - 1 && 0 <= h < fh2[x] ==> gclose(b, hb2[h]) > k + 1 + (d
                - 1) - 1 - x
            &&& forall|x: int, h: int| #![trigger fh2[x], hb2[h]] 0 < x < d - 1 && 0 <= h < fh2[x] ==> hb2[h] <= ls2[x - 1]
        }),
{
    lemma_holes_close_cover(es, k, os, ls, hb, fh);
    reveal(holes_list);
    let d = os.len() as int;
    let os2 = os.drop_last();
    let ls2 = ls.drop_last();
    let fh2 = fh.drop_last();
    let a = comp(es, k, os.len());
    let b = comp(es, k + 1, os2.len());
    let f = fh[d - 1];
    let hb2 = hb.subrange(0, f);
    lemma_comp(es, k, os.len());
    lemma_comp(es, k + 1, os2.len());
    assert forall|h: int| 0 <= h < hb2.len() implies 0 <= #[trigger] hb2[h] < k + 1 && hole(b, k + 1, hb2[h]) && hb2[h] <= ls2[d
        - 2] by {
        assert(hb2[h] == hb[h]);
        assert(gclose(a, hb[h]) > k + d - 1 - (d - 1));
        assert(hb[h] <= ls[d - 2]);
    }
    assert forall|x: int, h: int| #![trigger fh2[x], hb2[h]] 0 <= x < d - 1 && fh2[x] <= h < hb2.len() implies gclose(b, hb2[h])
        <= k + 1 + (d - 1) - 1 - x && os2[x] < hb2[h] by {
        assert(hb2[h] == hb[h] && fh2[x] == fh[x] && os2[x] == os[x]);
    }
    assert forall|x: int, h: int| #![trigger fh2[x], hb2[h]] 0 <= x < d - 1 && 0 <= h < fh2[x] implies gclose(b, hb2[h]) > k + 1
        + (d - 1) - 1 - x by {
        assert(hb2[h] == hb[h] && fh2[x] == fh[x]);
    }
    assert forall|x: int, h: int| #![trigger fh2[x], hb2[h]] 0 < x < d - 1 && 0 <= h < fh2[x] implies hb2[h] <= ls2[x - 1] by {
        assert(hb2[h] == hb[h] && fh2[x] == fh[x] && ls2[x - 1] == ls[x - 1]);
    }
}

/// After a `)`, every hole is still among the holes left: the group's
/// own are its `)`'s, at `k`, and no hole of the `)`s after.
#[verifier::spinoff_prover]
proof fn lemma_holes_close_cover(es: Seq<GTok>, k: int, os: Seq<int>, ls: Seq<int>, hb: Seq<int>, fh: Seq<int>)
    requires
        1 <= k < es.len(),
        os.len() >= 2,
        ls.len() == os.len(),
        fh.len() == os.len(),
        es[k] is Close,
        rel(es, k, os.len(), (os.len() - 1) as nat, 0, false, 0),
        holes_ok(es, k, os, ls, hb, fh),
    ensures
        holes_cover(es, k + 1, os.drop_last(), hb.subrange(0, fh[os.len() - 1])),
{
    reveal(holes_cover);
    reveal(holes_list);
    let d = os.len() as int;
    let os2 = os.drop_last();
    assert(os2.len() == (os.len() - 1) as nat);
    let a = comp(es, k, os.len());
    let b = comp(es, k + 1, os2.len());
    let f = fh[d - 1];
    let hb2 = hb.subrange(0, f);
    lemma_comp(es, k, os.len());
    lemma_comp(es, k + 1, os2.len());
    assert forall|i: int| 0 <= i < k + 1 && #[trigger] hole(b, k + 1, i) implies gclose(b, i) < k + 1 + (d - 1) && hb2.contains(
        i,
    ) by {
        assert(i < k);
        assert(b[i] == a[i]);
        assert(hole(a, k, i));
        let h = choose|h: int| 0 <= h < hb.len() && hb[h] == i;
        if h >= f {
            assert(gclose(a, hb[h]) <= k + d - 1 - (d - 1));
        }
        assert(hb2[h] == i);
    }
}

/// The holes' starts only grow from frame to frame.
proof fn lemma_fh_mono(fh: Seq<int>, x: int, y: int)
    requires
        0 <= x <= y < fh.len(),
        forall|z: int| 0 < z < fh.len() ==> fh[z - 1] <= #[trigger] fh[z],
    ensures
        fh[x] <= fh[y],
    decreases y - x,
{
    if x < y {
        lemma_fh_mono(fh, x, y - 1);
        assert(fh[y - 1] <= fh[y]);
    }
}

/// At the start, the outer group's `(` read: one group open, no holes.
pub(super) proof fn lemma_inv_start(es: Seq<GTok>)
    requires
        es.len() >= 2,
        es[0] is Open,
        small(1, 1),
    ensures
        lay_inv(es, 1, seq![0int], seq![0int], Seq::empty(), seq![0int]),
{
    let a = comp(es, 1, 1);
    lemma_comp(es, 1, 1);
    lemma_scan_step(a, 1, 0);
    assert(gclose(a, 0) == 1 && nxt(a, 0) == 1);
    reveal(fr_ok);
    reveal(opens_ok);
    reveal(seps_ok);
    reveal(holes_cover);
    reveal(holes_list);
}

// ---- The literal and class tables ----

/// A run of literal characters from `m` that ends before `n`, the
/// elements alike to `n`: its characters are the same.
pub(super) proof fn lemma_run_chars_prefix(a: Seq<GTok>, b: Seq<GTok>, m: int, n: int)
    requires
        0 <= m < n,
        n <= a.len(),
        n <= b.len(),
        forall|i: int| 0 <= i < n ==> #[trigger] a[i] == b[i],
        !pchar(a, n - 1),
    ensures
        run_chars(a, m) == run_chars(b, m),
    decreases n - m,
{
    if pchar(a, m) {
        assert(m < n - 1);
        lemma_run_chars_prefix(a, b, m + 1, n);
    }
}

/// A run of literal characters from `m` in two runs of elements alike
/// before `n`, each with no literal character at `n`: its characters are
/// the same.
pub(super) proof fn lemma_run_chars_end(a: Seq<GTok>, b: Seq<GTok>, m: int, n: int)
    requires
        0 <= m <= n,
        n < a.len(),
        n < b.len(),
        forall|i: int| 0 <= i < n ==> #[trigger] a[i] == b[i],
        !pchar(a, n),
        !pchar(b, n),
    ensures
        run_chars(a, m) == run_chars(b, m),
    decreases n - m,
{
    if m < n {
        assert(a[m] == b[m]);
        lemma_run_chars_end(a, b, m + 1, n);
    }
}

/// Two runs of elements alike before `n`, the element before `n` no
/// literal character, or neither's at `n` one: the literal and class
/// tables of the elements before `n` are the same.
pub(super) proof fn lemma_tables_prefix(a: Seq<GTok>, b: Seq<GTok>, n: int)
    requires
        0 <= n <= a.len(),
        n <= b.len(),
        forall|i: int| 0 <= i < n ==> #[trigger] a[i] == b[i],
        n == 0 || !pchar(a, n - 1) || (n < a.len() && n < b.len() && !pchar(a, n) && !pchar(b, n)),
    ensures
        glits(a, n) == glits(b, n),
        gcls(a, n) == gcls(b, n),
    decreases n,
{
    if n > 0 {
        let m = n - 1;
        // The tables before `m`: the runs that start before it end before
        // it, or at it, the run's last character.
        lemma_tables_prefix_at(a, b, m, n);
    }
}

/// [`lemma_tables_prefix`] for the elements before `m <= n`.
proof fn lemma_tables_prefix_at(a: Seq<GTok>, b: Seq<GTok>, m: int, n: int)
    requires
        0 <= m <= n,
        n <= a.len(),
        n <= b.len(),
        forall|i: int| 0 <= i < n ==> #[trigger] a[i] == b[i],
        n == 0 || !pchar(a, n - 1) || (n < a.len() && n < b.len() && !pchar(a, n) && !pchar(b, n)),
    ensures
        glits(a, m) == glits(b, m),
        gcls(a, m) == gcls(b, m),
    decreases m,
{
    if m > 0 {
        lemma_tables_prefix_at(a, b, m - 1, n);
        let i = m - 1;
        assert(a[i] == b[i]);
        assert(pchar(a, i) == pchar(b, i));
        if i > 0 {
            assert(pchar(a, i - 1) == pchar(b, i - 1));
        }
        if m < n {
            assert(pchar(a, m) == pchar(b, m));
        } else if !pchar(a, m - 1) {
        } else {
            assert(!pchar(a, m) && !pchar(b, m));
        }
        if lit_start(a, i) {
            if !pchar(a, n - 1) {
                lemma_run_chars_prefix(a, b, i, n);
            } else {
                lemma_run_chars_end(a, b, i, n);
            }
        }
    }
}

/// The literal and class tables before element `k`, the run of literal
/// characters from `rs` to `k` its last: its characters, one entry, when
/// two or more; none, alone.
pub(super) proof fn lemma_run_tables(a: Seq<GTok>, rs: int, m: int)
    requires
        0 <= rs <= m < a.len(),
        !pchar(a, m),
        forall|i: int| rs <= i < m ==> #[trigger] pchar(a, i),
        rs == 0 || !pchar(a, rs - 1),
    ensures
        glits(a, m) == glits(a, rs) + if m - rs >= 2 {
            seq![run_chars(a, rs)]
        } else {
            Seq::empty()
        },
        gcls(a, m) == gcls(a, rs),
{
    lemma_run_tables_at(a, rs, m, m);
}

/// [`lemma_run_tables`] for the elements before `n`, from `rs` to `m`.
proof fn lemma_run_tables_at(a: Seq<GTok>, rs: int, m: int, n: int)
    requires
        0 <= rs <= n <= m < a.len(),
        !pchar(a, m),
        forall|i: int| rs <= i < m ==> #[trigger] pchar(a, i),
        rs == 0 || !pchar(a, rs - 1),
    ensures
        glits(a, n) == glits(a, rs) + if n > rs && m - rs >= 2 {
            seq![run_chars(a, rs)]
        } else {
            Seq::empty()
        },
        gcls(a, n) == gcls(a, rs),
    decreases n - rs,
{
    if n > rs {
        let i = n - 1;
        lemma_run_tables_at(a, rs, m, i);
        assert(pchar(a, i));
        let t = a[i]->P_0;
        assert(t is Char);
        assert(gcls(a, n) == gcls(a, i) + crate::compile::subset::tok_classes(t));
        assert(crate::compile::subset::tok_classes(t) =~= Seq::<ISet<u32>>::empty());
        if i == rs {
            if rs + 1 < m {
                assert(pchar(a, rs + 1));
            }
            assert(lit_start(a, i) == (m - rs >= 2));
        } else {
            assert(pchar(a, i - 1));
            assert(!lit_start(a, i));
        }
        assert(glits(a, n) =~= glits(a, rs) + if n > rs && m - rs >= 2 {
            seq![run_chars(a, rs)]
        } else {
            Seq::empty()
        });
    } else {
        assert(glits(a, n) =~= glits(a, rs) + Seq::<Seq<u32>>::empty());
    }
}

/// A run of literal characters from `rs` before `k`, read in the
/// completion `b` after the character at `k`, and in `a` before it: one
/// character more.
pub(super) proof fn lemma_run_chars_more(a: Seq<GTok>, b: Seq<GTok>, rs: int, k: int)
    requires
        0 <= rs <= k,
        k < a.len(),
        k + 1 < b.len(),
        forall|i: int| 0 <= i < k ==> #[trigger] a[i] == b[i],
        forall|i: int| rs <= i < k ==> #[trigger] pchar(a, i),
        !pchar(a, k),
        pchar(b, k),
        !pchar(b, k + 1),
    ensures
        run_chars(b, rs) == run_chars(a, rs).push(tok_char(b[k]->P_0)),
    decreases k - rs,
{
    if rs < k {
        lemma_run_chars_more(a, b, rs + 1, k);
        assert(b[rs] == a[rs]);
        assert(pchar(a, rs));
        assert(pchar(b, rs));
        assert(run_chars(b, rs) =~= seq![tok_char(b[rs]->P_0)] + run_chars(b, rs + 1));
        assert(run_chars(a, rs) =~= seq![tok_char(a[rs]->P_0)] + run_chars(a, rs + 1));
        assert(run_chars(b, rs) =~= run_chars(a, rs).push(tok_char(b[k]->P_0)));
    } else {
        assert(run_chars(b, k + 1) =~= Seq::<u32>::empty());
        assert(run_chars(a, k) =~= Seq::<u32>::empty());
        assert(run_chars(b, k) =~= seq![tok_char(b[k]->P_0)]);
    }
}

// ---- A `)?` (the third insertion lemma) ----

/// A `)?` read at `k`, `d` groups open, the elements before it in the
/// completion `a`: `o`, a `(`, is the innermost open
/// group's (its `)` is at `k`, and no other `(`'s is), and every hole
/// left once its group's are filled is before it.
pub(super) open spec fn opt_at(es: Seq<GTok>, k: int, d: nat, o: int) -> bool {
    let a = comp(es, k, d);
    &&& 0 <= o < k < es.len()
    &&& d >= 2
    &&& small(k, d)
    &&& es[k] == GTok::Close(true)
    &&& a[o] is Open
    &&& gclose(a, o) == k
    &&& forall|i: int| 0 <= i < k && i != o && a[i] is Open ==> #[trigger] gclose(a, i) != k
    &&& forall|i: int| 0 <= i < k && #[trigger] hole(a, k + 1, i) ==> i < o
}

/// After a `)?`, element `i`'s facts before it: the same but for the
/// targets, and `o`'s group optional.
pub(super) proof fn lemma_opt_facts(es: Seq<GTok>, k: int, d: nat, o: int, i: int)
    requires
        opt_at(es, k, d, o),
        0 <= i < k,
    ensures
        ({
            let a = comp(es, k, d);
            let b = comp(es, k + 1, (d - 1) as nat);
            let fa = facts(a, i);
            let fb = facts(b, i);
            &&& b[i] == a[i] && b.len() == a.len()
            &&& nxt(b, i) == nxt(a, i) && gclose(b, i) == gclose(a, i)
            &&& i < nxt(a, i) <= a.len() && i < gclose(a, i) <= a.len()
            &&& hole(b, k + 1, i) == hole(a, k + 1, i)
            &&& fb.e == fa.e && fb.prev == fa.prev && fb.lit == fa.lit && fb.nl == fa.nl && fb.nc == fa.nc
            &&& fb.cap == fa.cap && fb.reg == fa.reg && fb.alt == fa.alt
            &&& fa.e is Open ==> fb.opt == (fa.opt || i == o)
            &&& i == o ==> !fa.opt
            &&& esz(fb) == esz(fa) + if i == o {
                1int
            } else {
                0int
            }
        }),
{
    let a = comp(es, k, d);
    let b = comp(es, k + 1, (d - 1) as nat);
    lemma_comp(es, k, d);
    lemma_comp(es, k + 1, (d - 1) as nat);
    lemma_comp_close(es, k, d, i + 1, 0);
    lemma_gnext_ge(a, i + 1, 0);
    lemma_gcl_ge(a, i + 1, 0);
    assert forall|x: int| 0 <= x < i + 1 implies #[trigger] a[x] == b[x] by {}
    lemma_counts_prefix(a, b, i);
    lemma_gob_prefix(a, b, i, 0);
    lemma_gob_lt(a, i, 0);
    let g = gop(a, i);
    if 0 <= g {
        lemma_counts_prefix(a, b, g);
    }
    assert(pchar(a, i + 1) == pchar(b, i + 1));
    assert(pchar(a, i - 1) == pchar(b, i - 1));
    let n = nxt(a, i);
    if 0 <= n < a.len() {
        assert(n == k ==> a[n] is Close && b[n] is Close);
        assert(n != k ==> a[n] == b[n]);
    }
}

/// After a `)?`, the code of every element past `o` starts one on.
pub(super) proof fn lemma_opt_cpos(es: Seq<GTok>, k: int, d: nat, o: int)
    requires
        opt_at(es, k, d, o),
    ensures
        forall|x: int| 0 <= x <= k ==> #[trigger] cpos(comp(es, k + 1, (d - 1) as nat), x) == cpos(comp(es, k, d), x) + if x > o {
            1int
        } else {
            0int
        },
{
    let a = comp(es, k, d);
    let b = comp(es, k + 1, (d - 1) as nat);
    lemma_comp(es, k, d);
    lemma_comp(es, k + 1, (d - 1) as nat);
    assert forall|i: int| 0 <= i < k implies #[trigger] esize(b, i) == esize(a, i) + if i == o {
        1int
    } else {
        0int
    } by {
        lemma_opt_facts(es, k, d, o, i);
        lemma_esz(a, i);
        lemma_esz(b, i);
    }
    lemma_cpos_shift(a, b, k, o, 1);
}

/// The `Split` a `)?` at `k` puts in at the start of `o`'s code: on into
/// the group, or past its `)`, where the code ends, after a capturing
/// group's `Capture`.
pub(super) open spec fn opt_split_at(es: Seq<GTok>, k: int, d: nat, o: int) -> Inst {
    let a = comp(es, k, d);
    Inst::Split {
        first: (cpos(a, o) + 1) as u32,
        second: (cpos(a, k) + 1 + if a[o] == GTok::Open(true) {
            1int
        } else {
            0int
        }) as u32,
    }
}

/// After a `)?`, an element before `o`: its code is as it was, and every
/// target in it is at or before the start of `o`'s code.
proof fn lemma_opt_before(es: Seq<GTok>, k: int, d: nat, o: int, i: int)
    requires
        opt_at(es, k, d, o),
        0 <= i < o,
    ensures
        ({
            let a = comp(es, k, d);
            let b = comp(es, k + 1, (d - 1) as nat);
            &&& ecode_h(facts(b, i), hole(b, k + 1, i)) == ecode_h(facts(a, i), hole(a, k + 1, i))
            &&& tgts_le(facts(a, i), hole(a, k + 1, i), cpos(a, o))
        }),
{
    let a = comp(es, k, d);
    let b = comp(es, k + 1, (d - 1) as nat);
    lemma_comp(es, k, d);
    lemma_opt_facts(es, k, d, o, i);
    lemma_opt_cpos(es, k, d, o);
    lemma_nest(a, k, o, i);
    lemma_esz(a, i);
    lemma_cpos_mono(a, i, o);
    let fa = facts(a, i);
    let fb = facts(b, i);
    let h = hole(a, k + 1, i);
    let n = nxt(a, i);
    let g = gclose(a, i);
    let s = cpos(a, o);
    lemma_gcode_len(a, i);
    lemma_gcode_len(a, n);
    lemma_gcode_len(a, g);
    if g + 1 <= a.len() {
        lemma_gcode_len(a, g + 1);
    }
    if (fa.e is Open || fa.e is Bar) && fa.alt {
        assert(n < k && n != o);
        lemma_esz(a, n);
        lemma_cpos_mono(a, n, o);
        assert(fb.pn == fa.pn);
    }
    if fa.e is Open && fa.opt {
        assert(g < k);
        lemma_cpos_mono(a, g + 1, o);
        assert(fb.pg1 == fa.pg1);
    }
    if fa.e is Bar && !h {
        if g == k {
            // Its group's `(` is before it, but the `(` the `)` at `k`
            // closes is `o`, after it.
            crate::compile::gseq::lemma_gob_gcl(a, i + 1, 0);
            crate::compile::gseq::lemma_gop_close(a, o);
            lemma_gob_lt(a, i + 1, 0);
        }
        assert(g < k);
        lemma_cpos_mono(a, g, o);
        assert(fb.pg == fa.pg);
    }
    assert(fb.p0 == fa.p0);
    assert(agree(fb, fa, h));
    assert(tgts_le(fa, h, s));
    lemma_agree(fb, fa, h);
}

/// After a `)?`, `o` itself: its code gains the `Split` in front, past a
/// capturing group's `Capture` at the end, and its own targets, past it,
/// move one on.
proof fn lemma_opt_at_o(es: Seq<GTok>, k: int, d: nat, o: int)
    requires
        opt_at(es, k, d, o),
    ensures
        ({
            let a = comp(es, k, d);
            let b = comp(es, k + 1, (d - 1) as nat);
            let s = cpos(a, o);
            &&& ecode_h(facts(b, o), hole(b, k + 1, o)) == seq![opt_split_at(es, k, d, o)] + reloc(
                ecode_h(facts(a, o), hole(a, k + 1, o)),
                s,
            )
        }),
{
    let a = comp(es, k, d);
    let b = comp(es, k + 1, (d - 1) as nat);
    lemma_comp(es, k, d);
    lemma_comp(es, k + 1, (d - 1) as nat);
    lemma_opt_facts(es, k, d, o, o);
    lemma_opt_cpos(es, k, d, o);
    let fa = facts(a, o);
    let fb = facts(b, o);
    let n = nxt(a, o);
    let s = cpos(a, o);
    lemma_gcode_len(a, o);
    lemma_gcode_len(a, n);
    lemma_gcode_len(a, k);
    lemma_gnext_ge(a, o + 1, 0);
    lemma_gnext_le_gcl(a, o + 1, 0);
    lemma_cpos_mono(a, o, n);
    assert(fb.p0 == s);
    assert(gclose(b, o) == k);
    assert(fb.pg1 == cpos(b, k + 1));
    assert(b[k] == GTok::Close(true));
    lemma_gob_lt(b, k, 0);
    assert(gop(b, k) == o) by {
        crate::compile::gseq::lemma_gop_close(b, o);
    }
    // The `)?`'s own code: a capturing group's `Capture`.
    let cap = a[o] == GTok::Open(true);
    assert(b[o] == a[o]);
    assert(gcap(b, k) == cap);
    lemma_esz(b, k);
    assert(cpos(b, k + 1) == cpos(b, k) + esize(b, k));
    assert(fb.pg1 == cpos(a, k) + 1 + if cap {
        1int
    } else {
        0int
    });
    if fa.alt {
        assert(n <= k);
        assert(n < k);
        assert(fb.pn == fa.pn + 1);
    }
    assert(!hole(a, k + 1, o) && !hole(b, k + 1, o));
    assert(ecode_h(fb, false) =~= seq![opt_split_at(es, k, d, o)] + reloc(ecode_h(fa, false), s));
}

/// After a `)?`, an element past `o`: its code is as it was, every
/// target one on, and every target in it is past the start of `o`'s
/// code.
#[verifier::spinoff_prover]
proof fn lemma_opt_after(es: Seq<GTok>, k: int, d: nat, o: int, i: int)
    requires
        opt_at(es, k, d, o),
        o < i < k,
    ensures
        ({
            let a = comp(es, k, d);
            let b = comp(es, k + 1, (d - 1) as nat);
            &&& ecode_h(facts(b, i), hole(b, k + 1, i)) == ecode_h(moved(facts(a, i)), hole(a, k + 1, i))
            &&& tgts_gt(facts(a, i), hole(a, k + 1, i), cpos(a, o))
        }),
{
    let a = comp(es, k, d);
    let b = comp(es, k + 1, (d - 1) as nat);
    lemma_comp(es, k, d);
    lemma_opt_facts(es, k, d, o, i);
    lemma_opt_cpos(es, k, d, o);
    lemma_esz(a, i);
    lemma_cpos_mono(a, o, i);
    let fa = facts(a, i);
    let fb = facts(b, i);
    let h = hole(a, k + 1, i);
    let n = nxt(a, i);
    let g = gclose(a, i);
    let s = cpos(a, o);
    assert(!h);
    lemma_cpos_mono(a, i, n);
    lemma_cpos_mono(a, i, g);
    lemma_gcode_len(a, o);
    lemma_gcode_len(a, i);
    lemma_gcode_len(a, n);
    lemma_gcode_len(a, g);
    if g + 1 <= a.len() {
        lemma_cpos_mono(a, i, g + 1);
        lemma_gcode_len(a, g + 1);
    }
    assert(fb.p0 == fa.p0 + 1);
    if (fa.e is Open || fa.e is Bar) && fa.alt {
        assert(n < k);
        assert(fb.pn == fa.pn + 1);
    }
    if fa.e is Open && fa.opt {
        assert(g < k);
        assert(fb.pg1 == fa.pg1 + 1);
    }
    if fa.e is Bar {
        assert(g <= k);
        assert(fb.pg == fa.pg + 1);
    }
    assert(agree(fb, moved(fa), h));
    assert(tgts_gt(fa, h, s));
    lemma_agree(fb, moved(fa), h);
}

/// The insertion at a `)?`: the code before it after it is the code
/// before it (its group's holes filled) with [`opt_split_at`] put in at
/// the start of `o`'s code, and every target past that point one on.
pub(super) proof fn lemma_opt_code(es: Seq<GTok>, k: int, d: nat, o: int, n: int)
    requires
        opt_at(es, k, d, o),
        0 <= n <= k,
    ensures
        ({
            let a = comp(es, k, d);
            let b = comp(es, k + 1, (d - 1) as nat);
            let s = cpos(a, o);
            &&& n <= o ==> wcode(b, k + 1, n) == wcode(a, k + 1, n) && reloc(wcode(a, k + 1, n), s) == wcode(a, k + 1, n)
            &&& n > o ==> wcode(b, k + 1, n) == ins(wcode(a, k + 1, n), s, opt_split_at(es, k, d, o))
        }),
    decreases n,
{
    let a = comp(es, k, d);
    let b = comp(es, k + 1, (d - 1) as nat);
    let s = cpos(a, o);
    let x = opt_split_at(es, k, d, o);
    lemma_comp(es, k, d);
    lemma_gcode_len(a, o);
    if n == 0 {
        assert(reloc(Seq::<Inst>::empty(), s) =~= Seq::<Inst>::empty());
    } else {
        let i = n - 1;
        lemma_opt_code(es, k, d, o, i);
        let ca = wcode(a, k + 1, i);
        let ea = ecode_h(facts(a, i), hole(a, k + 1, i));
        assert(wcode(a, k + 1, n) == ca + ea);
        assert(wcode(b, k + 1, n) == wcode(b, k + 1, i) + ecode_h(facts(b, i), hole(b, k + 1, i)));
        lemma_wcode_len(a, k + 1, i);
        lemma_gcode_len(a, a.len() as int);
        lemma_cpos_mono(a, o, a.len() as int);
        if i < o {
            lemma_opt_before(es, k, d, o, i);
            lemma_reloc_le(facts(a, i), hole(a, k + 1, i), s);
            lemma_reloc_cat(ca, ea, s);
        } else if i == o {
            lemma_opt_at_o(es, k, d, o);
            lemma_reloc_cat(ca, ea, s);
            assert(reloc(ca + ea, s).insert(s, x) =~= ca + (seq![x] + reloc(ea, s)));
        } else {
            lemma_opt_after(es, k, d, o, i);
            lemma_reloc_gt(facts(a, i), hole(a, k + 1, i), s);
            lemma_cpos_mono(a, o, i);
            lemma_ins_cat(ca, ea, s, x);
        }
    }
}

} // verus!
