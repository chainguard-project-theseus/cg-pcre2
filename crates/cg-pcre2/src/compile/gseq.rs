//! The programs [`compile`](super::compile) makes of a pattern of
//! alternatives and groups, capturing ones too
//! ([`cg_pcre2_syntax::subset::ir_is_cgseq`]), as specifications over its
//! elements ([`GTok`]), read as one outer group ([`wrap`]): stage proofs
//! (verus/theorems/DE1.md, items 11 and 12) that the grouped direct emit
//! (`direct::grp`) emits [`gprog`] of, and that
//! `engine::grouped_emit_is_the_full_compile` composes (item 22).

#[cfg(verus_keep_ghost)]
use super::subset;
#[cfg(verus_keep_ghost)]
use super::subset::{tok_classes, tok_code};
#[cfg(verus_keep_ghost)]
use super::{Compiler, Task, alts, ntoks, seg_stack, seg_start, seg_task};
#[cfg(verus_keep_ghost)]
use crate::options::UTF;
#[cfg(verus_keep_ghost)]
use crate::vm::{CodeUnit, Inst, Program};
#[cfg(verus_keep_ghost)]
use cg_pcre2_syntax::Width;
#[cfg(verus_keep_ghost)]
use cg_pcre2_syntax::ir;
#[cfg(verus_keep_ghost)]
use cg_pcre2_syntax::ir::{Ir, NodeId};
#[cfg(verus_keep_ghost)]
use cg_pcre2_syntax::subset::{
    GTok, Tok, apart, carest, ccrest, cigt, cigts, cigw, cigws, fcaps, igcaps, igmid, ncap,
    tok_char,
};
use vstd::prelude::*;

verus! {

// ---- The program ----

/// A pattern's elements as the program reads them: one outer group.
pub open spec fn wrap(ts: Seq<GTok>) -> Seq<GTok> {
    seq![GTok::Open(false)] + ts + seq![GTok::Close(false)]
}

/// From element `j` of `es` on, `d` groups in, the first `|` or `)` of
/// the group the scan is in; past the end if none.
pub open spec fn gnext(es: Seq<GTok>, j: int, d: nat) -> int
    decreases es.len() - j,
{
    if 0 <= j < es.len() {
        match es[j] {
            GTok::Open(_) => gnext(es, j + 1, d + 1),
            GTok::Close(_) => if d == 0 {
                j
            } else {
                gnext(es, j + 1, (d - 1) as nat)
            },
            GTok::Bar => if d == 0 {
                j
            } else {
                gnext(es, j + 1, d)
            },
            GTok::P(_) | GTok::A(_) => gnext(es, j + 1, d),
        }
    } else {
        es.len() as int
    }
}

/// From element `j` of `es` on, `d` groups in, the `)` of the group the
/// scan is in; past the end if none.
pub open spec fn gcl(es: Seq<GTok>, j: int, d: nat) -> int
    decreases es.len() - j,
{
    if 0 <= j < es.len() {
        match es[j] {
            GTok::Open(_) => gcl(es, j + 1, d + 1),
            GTok::Close(_) => if d == 0 {
                j
            } else {
                gcl(es, j + 1, (d - 1) as nat)
            },
            _ => gcl(es, j + 1, d),
        }
    } else {
        es.len() as int
    }
}

/// The separator after the `(` or `|` at `i`: the next `|` or `)` of its
/// group.
pub open spec fn nxt(es: Seq<GTok>, i: int) -> int {
    gnext(es, i + 1, 0)
}

/// The `)` of the group of the `(` or `|` at `i`.
pub open spec fn gclose(es: Seq<GTok>, i: int) -> int {
    gcl(es, i + 1, 0)
}

/// Another alternative follows the one after the `(` or `|` at `i`.
pub open spec fn galt(es: Seq<GTok>, i: int) -> bool {
    let k = nxt(es, i);
    0 <= k < es.len() && es[k] is Bar
}

/// The group whose `(` is at `i` is optional: its `)` is a `)?`
/// (`Close(true)`).
pub open spec fn gopt(es: Seq<GTok>, i: int) -> bool {
    let k = gclose(es, i);
    0 <= k < es.len() && es[k] == GTok::Close(true)
}

/// The `Split` before an optional group whose `(` is at `i`: on into the
/// group, or past its `)`.
pub open spec fn opt_split(es: Seq<GTok>, i: int) -> Inst {
    Inst::Split { first: (cpos(es, i) + 1) as u32, second: cpos(es, gclose(es, i) + 1) as u32 }
}

/// From just below element `j` of `es` down, `d` groups out, the `(` of
/// the group the scan is in; -1 if none.
pub open spec fn gob(es: Seq<GTok>, j: int, d: nat) -> int
    decreases j,
{
    if 0 < j <= es.len() {
        match es[j - 1] {
            GTok::Close(_) => gob(es, j - 1, d + 1),
            GTok::Open(_) => if d == 0 {
                j - 1
            } else {
                gob(es, j - 1, (d - 1) as nat)
            },
            _ => gob(es, j - 1, d),
        }
    } else {
        -1
    }
}

/// The `(` of the group whose `)` is at `j`.
pub open spec fn gop(es: Seq<GTok>, j: int) -> int {
    gob(es, j, 0)
}

/// The `)` at `j` closes a capturing group.
pub open spec fn gcap(es: Seq<GTok>, j: int) -> bool {
    let q = gop(es, j);
    0 <= q < es.len() && es[q] == GTok::Open(true)
}

/// How many of the elements before `n` open a capturing group: the
/// register the start of the next one goes in.
pub open spec fn gnr(es: Seq<GTok>, n: int) -> int
    decreases n,
{
    if n <= 0 {
        0
    } else {
        gnr(es, n - 1) + if es[n - 1] == GTok::Open(true) {
            1int
        } else {
            0int
        }
    }
}

/// The group numbers `b + 1` to `b + m`.
pub open spec fn nums(b: int, m: int) -> Seq<u32> {
    Seq::new(m as nat, |t: int| (b + 1 + t) as u32)
}

/// The capturing groups numbered `s` are those whose `(` is among the
/// elements of `es` from `a` to `b`, each numbered by the `(`s before it
/// ([`gnr`]).
pub open spec fn caps_at(es: Seq<GTok>, s: Seq<u32>, a: int, b: int) -> bool {
    s == nums(gnr(es, a), gnr(es, b) - gnr(es, a))
}

/// Element `i` is a literal character.
pub open spec fn pchar(es: Seq<GTok>, i: int) -> bool {
    0 <= i < es.len() && (es[i] matches GTok::P(t) && t is Char)
}

/// Element `i` starts a run of two or more literal characters, which
/// compiles to one `Literal`.
pub open spec fn lit_start(es: Seq<GTok>, i: int) -> bool {
    pchar(es, i) && !pchar(es, i - 1) && pchar(es, i + 1)
}

/// How many instructions element `i` compiles to: a literal character
/// inside a run none, the run's first one, a piece its own; a `(` a
/// `RegSavePos` when its group captures, or a `Split` when it is optional,
/// and a `Split` when its group has alternatives; a `|` a `Jump`, and a
/// `Split` before another alternative; a `)` a `Capture` when its group
/// captures; an anchor its `Assert`.
pub open spec fn esize(es: Seq<GTok>, i: int) -> int {
    match es[i] {
        GTok::A(_) => 1,
        GTok::P(t) => if pchar(es, i - 1) && t is Char {
            0
        } else {
            tok_code(t, 0).len() as int
        },
        GTok::Open(c) => (if c && gopt(es, i) {
            2int
        } else if c || gopt(es, i) {
            1int
        } else {
            0int
        }) + if galt(es, i) {
            1int
        } else {
            0int
        },
        GTok::Bar => if galt(es, i) {
            2
        } else {
            1
        },
        GTok::Close(_) => if gcap(es, i) {
            1
        } else {
            0
        },
    }
}

/// Where the code of element `n` starts.
pub open spec fn cpos(es: Seq<GTok>, n: int) -> int
    decreases n,
{
    if n <= 0 {
        0
    } else {
        cpos(es, n - 1) + esize(es, n - 1)
    }
}

/// The literal table entries the elements before `n` add.
pub open spec fn gnl(es: Seq<GTok>, n: int) -> int
    decreases n,
{
    if n <= 0 {
        0
    } else {
        gnl(es, n - 1) + if lit_start(es, n - 1) {
            1int
        } else {
            0int
        }
    }
}

/// The class table entries the elements before `n` add.
pub open spec fn gnc(es: Seq<GTok>, n: int) -> int
    decreases n,
{
    if n <= 0 {
        0
    } else {
        gnc(es, n - 1) + match es[n - 1] {
            GTok::P(t) => tok_classes(t).len() as int,
            _ => 0int,
        }
    }
}

/// The `Split` before the alternative after the `(` or `|` at `i`, `off`
/// instructions into its code: to that alternative, or to the next
/// one's code, just after the next `|`'s `Jump`.
pub open spec fn split_at(es: Seq<GTok>, i: int, off: int) -> Inst {
    Inst::Split { first: (cpos(es, i) + off) as u32, second: (cpos(es, nxt(es, i)) + 1) as u32 }
}

/// The code of element `i`: a run's first literal character its
/// `Literal`, the literal table's next entry; another piece its own
/// ([`tok_code`]); a `(` of an optional group the `Split` that skips it
/// ([`opt_split`]), then of a capturing group the `RegSavePos` of its
/// start, in the register its number less one ([`gnr`]), then of a group
/// with alternatives its first alternative's `Split`; a `|` its `Jump` to the
/// group's end, and the next alternative's `Split` but before the last; a
/// capturing group's `)` its `Capture`; an anchor its `Assert`
/// ([`vm_anc`]).
pub open spec fn ecode(es: Seq<GTok>, i: int) -> Seq<Inst> {
    match es[i] {
        GTok::A(a) => seq![Inst::Assert(vm_anc(a))],
        GTok::P(t) => if pchar(es, i - 1) && t is Char {
            Seq::empty()
        } else if lit_start(es, i) {
            seq![Inst::Literal(gnl(es, i) as u32)]
        } else {
            tok_code(t, gnc(es, i))
        },
        GTok::Open(c) => if gopt(es, i) {
            if c {
                if galt(es, i) {
                    seq![opt_split(es, i), Inst::RegSavePos { reg: gnr(es, i) as u32 }, split_at(es, i, 3)]
                } else {
                    seq![opt_split(es, i), Inst::RegSavePos { reg: gnr(es, i) as u32 }]
                }
            } else if galt(es, i) {
                seq![opt_split(es, i), split_at(es, i, 2)]
            } else {
                seq![opt_split(es, i)]
            }
        } else if c {
            if galt(es, i) {
                seq![Inst::RegSavePos { reg: gnr(es, i) as u32 }, split_at(es, i, 2)]
            } else {
                seq![Inst::RegSavePos { reg: gnr(es, i) as u32 }]
            }
        } else if galt(es, i) {
            seq![split_at(es, i, 1)]
        } else {
            Seq::empty()
        },
        GTok::Bar => seq![Inst::Jump(cpos(es, gclose(es, i)) as u32)] + if galt(es, i) {
            seq![split_at(es, i, 2)]
        } else {
            Seq::empty()
        },
        GTok::Close(_) => if gcap(es, i) {
            seq![Inst::Capture { group: (gnr(es, gop(es, i)) + 1) as u32, reg: gnr(es, gop(es, i)) as u32 }]
        } else {
            Seq::empty()
        },
    }
}

/// The VM assertion of an anchor element: `$` its own, `^` (and any other)
/// the start of the subject.
pub open spec fn vm_anc(a: ir::Anchor) -> crate::vm::Anchor {
    match a {
        ir::Anchor::Dollar { endonly } => crate::vm::Anchor::Dollar { endonly },
        _ => crate::vm::Anchor::Circ,
    }
}

/// None of the elements `ts` is an anchor.
pub open spec fn noanc(ts: Seq<GTok>) -> bool {
    forall|t: int| 0 <= t < ts.len() ==> !(#[trigger] ts[t] is A)
}

/// The code of the elements before `n`.
pub open spec fn gcode(es: Seq<GTok>, n: int) -> Seq<Inst>
    decreases n,
{
    if n <= 0 {
        Seq::empty()
    } else {
        gcode(es, n - 1) + ecode(es, n - 1)
    }
}

/// The characters of the run of literal characters from `i` on.
pub open spec fn run_chars(es: Seq<GTok>, i: int) -> Seq<u32>
    decreases es.len() - i,
{
    if pchar(es, i) {
        seq![tok_char(es[i]->P_0)] + run_chars(es, i + 1)
    } else {
        Seq::empty()
    }
}

/// The literal table entries of the elements before `n`: each run's
/// characters.
pub open spec fn glits(es: Seq<GTok>, n: int) -> Seq<Seq<u32>>
    decreases n,
{
    if n <= 0 {
        Seq::empty()
    } else {
        glits(es, n - 1) + if lit_start(es, n - 1) {
            seq![run_chars(es, n - 1)]
        } else {
            Seq::empty()
        }
    }
}

/// The class table entries of the elements before `n`: each class's
/// members.
pub open spec fn gcls(es: Seq<GTok>, n: int) -> Seq<ISet<u32>>
    decreases n,
{
    if n <= 0 {
        Seq::empty()
    } else {
        gcls(es, n - 1) + match es[n - 1] {
            GTok::P(t) => tok_classes(t),
            _ => Seq::empty(),
        }
    }
}

/// The program of a pattern of alternatives and groups of elements
/// `ts`: its outer group's code ([`gcode`]), then `Match`.
pub open spec fn gprog(ts: Seq<GTok>) -> Seq<Inst> {
    gcode(wrap(ts), wrap(ts).len() as int).push(Inst::Match)
}

// ---- Sizes and prefixes ----

/// An element's code is [`esize`] long.
pub proof fn lemma_ecode_len(es: Seq<GTok>, i: int)
    requires
        0 <= i < es.len(),
    ensures
        ecode(es, i).len() == esize(es, i),
        0 <= esize(es, i) <= 3,
{
    if let GTok::P(t) = es[i] {
        if !(pchar(es, i - 1) && t is Char) && !lit_start(es, i) {
            assert(tok_code(t, gnc(es, i)).len() == tok_code(t, 0).len());
        }
    }
}

/// The code before element `n` is [`cpos`] long, at most three
/// instructions an element.
pub proof fn lemma_gcode_len(es: Seq<GTok>, n: int)
    requires
        0 <= n <= es.len(),
    ensures
        gcode(es, n).len() == cpos(es, n),
        0 <= cpos(es, n) <= 3 * n,
    decreases n,
{
    if n > 0 {
        lemma_gcode_len(es, n - 1);
        lemma_ecode_len(es, n - 1);
    }
}

/// The code before element `m` starts with the code before element `n`,
/// and element `n`'s code follows it.
pub proof fn lemma_gcode_prefix(es: Seq<GTok>, n: int, m: int)
    requires
        0 <= n <= m <= es.len(),
    ensures
        forall|k: int| 0 <= k < cpos(es, n) ==> #[trigger] gcode(es, m)[k] == gcode(es, n)[k],
        n < m ==> forall|t: int| 0 <= t < esize(es, n) ==> #[trigger] gcode(es, m)[cpos(es, n) + t] == ecode(es, n)[t],
        cpos(es, n) <= cpos(es, m),
    decreases m - n,
{
    lemma_gcode_len(es, n);
    lemma_gcode_len(es, m);
    if n < m {
        lemma_gcode_prefix(es, n, m - 1);
        lemma_gcode_len(es, m - 1);
        lemma_ecode_len(es, m - 1);
        assert forall|k: int| 0 <= k < cpos(es, n) implies #[trigger] gcode(es, m)[k] == gcode(es, n)[k] by {
            assert(gcode(es, m)[k] == gcode(es, m - 1)[k]);
        }
        lemma_ecode_len(es, n);
        if n == m - 1 {
            assert forall|t: int| 0 <= t < esize(es, n) implies #[trigger] gcode(es, m)[cpos(es, n) + t] == ecode(es, n)[t] by {}
        } else {
            lemma_gcode_prefix(es, n + 1, m - 1);
            lemma_gcode_len(es, n + 1);
            assert forall|t: int| 0 <= t < esize(es, n) implies #[trigger] gcode(es, m)[cpos(es, n) + t] == ecode(es, n)[t] by {
                assert(gcode(es, m)[cpos(es, n) + t] == gcode(es, m - 1)[cpos(es, n) + t]);
                assert(gcode(es, m - 1)[cpos(es, n) + t] == gcode(es, n + 1)[cpos(es, n) + t]);
            }
        }
    }
}

/// The literal and class table entries before element `n` number
/// [`gnl`] and [`gnc`].
pub proof fn lemma_gtables_len(es: Seq<GTok>, n: int)
    requires
        0 <= n,
    ensures
        glits(es, n).len() == gnl(es, n),
        gcls(es, n).len() == gnc(es, n),
    decreases n,
{
    if n > 0 {
        lemma_gtables_len(es, n - 1);
    }
}

// ---- Capturing groups ----

/// A scan back from the `)` the forward scan from `k`, `d` groups in,
/// stops at reads back to `k` at `d` groups out.
pub proof fn lemma_gob_gcl(es: Seq<GTok>, k: int, d: nat)
    requires
        0 <= k,
        gcl(es, k, d) < es.len(),
    ensures
        gob(es, gcl(es, k, d), 0) == gob(es, k, d),
    decreases es.len() - k,
{
    let c = gcl(es, k, d);
    if k < c {
        match es[k] {
            GTok::Open(_) => {
                assert(c == gcl(es, k + 1, d + 1));
                assert(gob(es, k + 1, d + 1) == gob(es, k, d));
                lemma_gob_gcl(es, k + 1, d + 1);
            },
            GTok::Close(_) => {
                assert(d > 0 && c == gcl(es, k + 1, (d - 1) as nat));
                assert(gob(es, k + 1, (d - 1) as nat) == gob(es, k, d));
                lemma_gob_gcl(es, k + 1, (d - 1) as nat);
            },
            _ => {
                assert(c == gcl(es, k + 1, d));
                assert(gob(es, k + 1, d) == gob(es, k, d));
                lemma_gob_gcl(es, k + 1, d);
            },
        }
    } else {
        lemma_gcl_ge(es, k, d);
        lemma_gcl_ge(es, k + 1, d + 1);
        lemma_gcl_ge(es, k + 1, d);
        if d > 0 {
            lemma_gcl_ge(es, k + 1, (d - 1) as nat);
        }
        assert(es[k] is Close && d == 0);
    }
}

/// The `(` of the group whose `)` closes the `(` at `i` is `i`.
pub proof fn lemma_gop_close(es: Seq<GTok>, i: int)
    requires
        0 <= i < es.len(),
        es[i] is Open,
        gclose(es, i) < es.len(),
    ensures
        gop(es, gclose(es, i)) == i,
{
    lemma_gob_gcl(es, i + 1, 0);
}

/// [`gnr`] grows with the elements, by at most one an element.
pub proof fn lemma_gnr_mono(es: Seq<GTok>, a: int, b: int)
    requires
        0 <= a <= b,
    ensures
        gnr(es, a) <= gnr(es, b) <= gnr(es, a) + (b - a),
        0 <= gnr(es, a) <= a,
    decreases b,
{
    if b > a {
        lemma_gnr_mono(es, a, b - 1);
    } else if a > 0 {
        lemma_gnr_mono(es, a - 1, a - 1);
    }
}

/// Over elements `g` at `j`, [`gnr`] counts their capturing `(`s.
pub proof fn lemma_gnr_at(es: Seq<GTok>, j: int, g: Seq<GTok>)
    requires
        at(es, j, g),
    ensures
        gnr(es, j + g.len()) == gnr(es, j) + ncap(g),
    decreases g.len(),
{
    if g.len() > 0 {
        let h = g.drop_last();
        assert(g =~= h + seq![g.last()]);
        lemma_at_split(es, j, h, seq![g.last()]);
        lemma_at_one(es, j + h.len(), g.last());
        lemma_gnr_at(es, j, h);
    }
}

/// [`caps_at`] of two runs of numbers one after the other, the first as
/// many as the capturing `(`s from `a` to `b`: each, from `a` to `b` and
/// from `b` to `c`.
pub proof fn lemma_caps_split(es: Seq<GTok>, x: Seq<u32>, y: Seq<u32>, a: int, b: int, c: int)
    requires
        caps_at(es, x + y, a, c),
        0 <= a <= b <= c,
        x.len() == gnr(es, b) - gnr(es, a),
    ensures
        caps_at(es, x, a, b),
        caps_at(es, y, b, c),
{
    lemma_gnr_mono(es, a, b);
    lemma_gnr_mono(es, b, c);
    let s = x + y;
    let ga = gnr(es, a);
    let gb = gnr(es, b);
    let gc = gnr(es, c);
    assert(s.len() == x.len() + y.len());
    assert(s.len() == gc - ga);
    assert forall|t: int| 0 <= t < x.len() implies #[trigger] x[t] == nums(gnr(es, a), gnr(es, b) - gnr(es, a))[t] by {
        assert(s[t] == x[t]);
    }
    assert(x =~= nums(gnr(es, a), gnr(es, b) - gnr(es, a)));
    assert forall|t: int| 0 <= t < y.len() implies #[trigger] y[t] == nums(gnr(es, b), gnr(es, c) - gnr(es, b))[t] by {
        assert(s[x.len() + t] == y[t]);
        assert(nums(ga, gc - ga)[x.len() + t] == ((ga + 1 + x.len() + t) as u32));
    }
    assert(y =~= nums(gnr(es, b), gnr(es, c) - gnr(es, b)));
}

/// The `(` of a capturing group at `p`, its numbers [`caps_at`] from `p`
/// to `c`: the group's number is one more than the capturing `(`s before
/// it, and the rest are numbered from just after it.
pub proof fn lemma_caps_first(es: Seq<GTok>, g: u32, y: Seq<u32>, p: int, c: int)
    requires
        caps_at(es, seq![g] + y, p, c),
        0 <= p < c,
        p < es.len(),
        p + 1 < u32::MAX,
        es[p] == GTok::Open(true),
    ensures
        g as int == gnr(es, p) + 1,
        caps_at(es, y, p + 1, c),
        gnr(es, p + 1) == gnr(es, p) + 1,
{
    lemma_caps_split(es, seq![g], y, p, p + 1, c);
    lemma_gnr_mono(es, 0, p);
    assert(nums(gnr(es, p), 1)[0] == g);
}

// ---- Scans past subtrees ----

/// The `n` elements of `es` from `j` hide no separator from a scan
/// [`gnext`] `dmin` or more groups in: it reads on past them alike.
pub open spec fn nskip(es: Seq<GTok>, j: int, n: int, dmin: nat) -> bool {
    forall|d: nat| d >= dmin ==> #[trigger] gnext(es, j, d) == gnext(es, j + n, d)
}

/// The `n` elements of `es` from `j` hide no `)` from a scan [`gcl`].
pub open spec fn cskip(es: Seq<GTok>, j: int, n: int) -> bool {
    forall|d: nat| #[trigger] gcl(es, j, d) == gcl(es, j + n, d)
}

/// Elements `j` to `j + n` of `es` are `s`.
pub open spec fn at(es: Seq<GTok>, j: int, s: Seq<GTok>) -> bool {
    0 <= j && j + s.len() <= es.len() && es.subrange(j, j + s.len() as int) == s
}

/// [`at`] of two sequences one after the other is [`at`] of each.
pub proof fn lemma_at_split(es: Seq<GTok>, j: int, a: Seq<GTok>, b: Seq<GTok>)
    ensures
        at(es, j, a + b) == (at(es, j, a) && at(es, j + a.len(), b)),
{
    if at(es, j, a + b) {
        assert(es.subrange(j, j + a.len() as int) =~= (a + b).subrange(0, a.len() as int));
        assert((a + b).subrange(0, a.len() as int) =~= a);
        assert(es.subrange(j + a.len(), j + a.len() + b.len()) =~= (a + b).subrange(a.len() as int, (a + b).len() as int));
        assert((a + b).subrange(a.len() as int, (a + b).len() as int) =~= b);
    }
    if at(es, j, a) && at(es, j + a.len(), b) {
        assert forall|k: int| 0 <= k < (a + b).len() implies #[trigger] es.subrange(j, j + (a + b).len() as int)[k] == (a + b)[k] by {
            if k < a.len() {
                assert(es.subrange(j, j + a.len() as int)[k] == a[k]);
            } else {
                assert(es.subrange(j + a.len(), j + a.len() + b.len())[k - a.len()] == b[k - a.len()]);
            }
        }
        assert(es.subrange(j, j + (a + b).len() as int) =~= a + b);
    }
}

/// [`at`] of one element is that element.
pub proof fn lemma_at_one(es: Seq<GTok>, j: int, x: GTok)
    ensures
        at(es, j, seq![x]) == (0 <= j < es.len() && es[j] == x),
{
    if 0 <= j < es.len() && es[j] == x {
        assert(es.subrange(j, j + 1) =~= seq![x]);
    }
    if at(es, j, seq![x]) {
        assert(es.subrange(j, j + 1)[0] == es[j]);
    }
}

/// Skips one after the other skip together.
pub proof fn lemma_skip_join(es: Seq<GTok>, j: int, n1: int, n2: int, dmin: nat)
    ensures
        nskip(es, j, n1, dmin) && nskip(es, j + n1, n2, dmin) ==> nskip(es, j, n1 + n2, dmin),
        cskip(es, j, n1) && cskip(es, j + n1, n2) ==> cskip(es, j, n1 + n2),
{
    if nskip(es, j, n1, dmin) && nskip(es, j + n1, n2, dmin) {
        assert forall|d: nat| d >= dmin implies #[trigger] gnext(es, j, d) == gnext(es, j + (n1 + n2), d) by {
            assert(gnext(es, j, d) == gnext(es, j + n1, d));
            assert(gnext(es, j + n1, d) == gnext(es, j + n1 + n2, d));
            assert(j + n1 + n2 == j + (n1 + n2));
        }
    }
    if cskip(es, j, n1) && cskip(es, j + n1, n2) {
        assert forall|d: nat| #[trigger] gcl(es, j, d) == gcl(es, j + (n1 + n2), d) by {
            assert(gcl(es, j, d) == gcl(es, j + n1, d));
            assert(gcl(es, j + n1, d) == gcl(es, j + n1 + n2, d));
            assert(j + n1 + n2 == j + (n1 + n2));
        }
    }
}

/// A weaker skip of the same elements.
pub proof fn lemma_skip_weaken(es: Seq<GTok>, j: int, n: int, a: nat, b: nat)
    requires
        nskip(es, j, n, a),
        a <= b,
    ensures
        nskip(es, j, n, b),
{
}

/// No elements skip.
pub proof fn lemma_skip_none(es: Seq<GTok>, j: int)
    ensures
        nskip(es, j, 0, 0),
        cskip(es, j, 0),
{
}

/// A piece or an anchor is no separator, a `|` none from inside a
/// group, and neither is a `)` to [`gcl`].
pub proof fn lemma_skip_elem(es: Seq<GTok>, j: int)
    requires
        0 <= j < es.len(),
    ensures
        es[j] is P || es[j] is A ==> nskip(es, j, 1, 0) && cskip(es, j, 1),
        es[j] is Bar ==> nskip(es, j, 1, 1) && cskip(es, j, 1),
{
}

/// A group, `(`, a body no scan from inside it stops in, and `)`, is
/// one no scan stops in.
pub proof fn lemma_skip_group(es: Seq<GTok>, j: int, nb: int)
    requires
        0 <= j,
        0 <= nb,
        j + nb + 1 < es.len(),
        es[j] is Open,
        es[j + 1 + nb] is Close,
        nskip(es, j + 1, nb, 1),
        cskip(es, j + 1, nb),
    ensures
        nskip(es, j, nb + 2, 0),
        cskip(es, j, nb + 2),
{
    assert forall|d: nat| #[trigger] gnext(es, j, d) == gnext(es, j + (nb + 2), d) by {
        assert(gnext(es, j, d) == gnext(es, j + 1, d + 1));
        assert(gnext(es, j + 1, d + 1) == gnext(es, j + 1 + nb, d + 1));
        assert(gnext(es, j + 1 + nb, d + 1) == gnext(es, j + 2 + nb, d));
    }
    assert forall|d: nat| #[trigger] gcl(es, j, d) == gcl(es, j + (nb + 2), d) by {
        assert(gcl(es, j, d) == gcl(es, j + 1, d + 1));
        assert(gcl(es, j + 1, d + 1) == gcl(es, j + 1 + nb, d + 1));
        assert(gcl(es, j + 1 + nb, d + 1) == gcl(es, j + 2 + nb, d));
    }
}

/// How deep in a scan must start to read past a subtree of class `c`
/// whose root has kind `k`: a body of alternatives hides its `|`s only
/// from inside a group.
pub open spec fn tdepth(nodes: Seq<ir::Node>, k: int, c: int) -> nat {
    if c == 2 && nodes[k].kind is Alternation {
        1
    } else {
        0
    }
}

/// A subtree's elements ([`cigt`]), where they are in `es`, are no
/// separator a scan stops at ([`tdepth`]), and hide no `)`: each `(` has
/// its `)`, and a `|` is only between a body's alternatives.
pub proof fn lemma_cskip_tree(nodes: Seq<ir::Node>, es: Seq<GTok>, k: int, c: int, j: int)
    requires
        0 <= k < nodes.len(),
        at(es, j, cigt(nodes, k, c)),
    ensures
        nskip(es, j, cigt(nodes, k, c).len() as int, tdepth(nodes, k, c)),
        cskip(es, j, cigt(nodes, k, c).len() as int),
    decreases k, c, 0int,
{
    let g = cigt(nodes, k, c);
    if !(0 <= c <= 2) {
        lemma_skip_none(es, j);
    } else if c == 2 && nodes[k].kind is Alternation {
        lemma_cskip_chain(nodes, es, nodes[k].kind->Alternation_0@, k, 1, j);
    } else if c >= 1 && nodes[k].kind is Concat {
        lemma_cskip_chain(nodes, es, nodes[k].kind->Concat_0@, k, 0, j);
    } else if c >= 1 {
        lemma_cskip_tree(nodes, es, k, c - 1, j);
    } else if nodes[k].kind is Group || nodes[k].kind is Capture {
        let ch = cg_pcre2_syntax::subset::igch(nodes[k].kind);
        let o = GTok::Open(nodes[k].kind is Capture);
        if ch < k {
            let b = cigt(nodes, ch, 2);
            assert(g == seq![o] + b + seq![GTok::Close(false)]);
            lemma_at_split(es, j, seq![o] + b, seq![GTok::Close(false)]);
            lemma_at_split(es, j, seq![o], b);
            lemma_at_one(es, j, o);
            lemma_at_one(es, j + 1 + b.len(), GTok::Close(false));
            lemma_cskip_tree(nodes, es, ch, 2, j + 1);
            lemma_skip_weaken(es, j + 1, b.len() as int, tdepth(nodes, ch, 2), 1);
            lemma_skip_group(es, j, b.len() as int);
        } else {
            lemma_skip_none(es, j);
        }
    } else if nodes[k].kind is Repeat && nodes[k].kind->Repeat_0.child.spec_index() >= k {
        lemma_skip_none(es, j);
    } else if nodes[k].kind is Repeat && (nodes[nodes[k].kind->Repeat_0.child.spec_index() as int].kind is Group
        || nodes[nodes[k].kind->Repeat_0.child.spec_index() as int].kind is Capture) {
        // A group made optional: `(`, its body, and `)?`.
        if cg_pcre2_syntax::subset::igrp(nodes, k) {
            let ch = cg_pcre2_syntax::subset::igrch(nodes, k);
            let b = cigt(nodes, ch, 2);
            let o = GTok::Open(nodes[nodes[k].kind->Repeat_0.child.spec_index() as int].kind is Capture);
            assert(g == seq![o] + b + seq![GTok::Close(true)]);
            lemma_at_split(es, j, seq![o] + b, seq![GTok::Close(true)]);
            lemma_at_split(es, j, seq![o], b);
            lemma_at_one(es, j, o);
            lemma_at_one(es, j + 1 + b.len(), GTok::Close(true));
            lemma_cskip_tree(nodes, es, ch, 2, j + 1);
            lemma_skip_weaken(es, j + 1, b.len() as int, tdepth(nodes, ch, 2), 1);
            lemma_skip_group(es, j, b.len() as int);
        } else {
            lemma_skip_none(es, j);
        }
    } else {
        lemma_at_one(es, j, g[0]);
        lemma_skip_elem(es, j);
    }
}

/// A chain's elements ([`cigts`]), where they are in `es`, hide no `)`,
/// and no separator from a scan but, between alternatives, from inside a
/// group.
pub proof fn lemma_cskip_chain(nodes: Seq<ir::Node>, es: Seq<GTok>, ids: Seq<ir::NodeId>, hi: int, c: int, j: int)
    requires
        0 <= c <= 1,
        hi <= nodes.len(),
        at(es, j, cigts(nodes, ids, hi, c)),
    ensures
        nskip(es, j, cigts(nodes, ids, hi, c).len() as int, c as nat),
        cskip(es, j, cigts(nodes, ids, hi, c).len() as int),
    decreases hi, c, ids.len(),
{
    if ids.len() > 0 {
        let x = ids.last().spec_index() as int;
        let a = cigts(nodes, ids.drop_last(), hi, c);
        let bar: Seq<GTok> = if c == 1 && ids.len() > 1 { seq![GTok::Bar] } else { Seq::empty() };
        let g: Seq<GTok> = if x < hi { cigt(nodes, x, c) } else { Seq::empty() };
        assert(cigts(nodes, ids, hi, c) == a + bar + g);
        lemma_at_split(es, j, a + bar, g);
        lemma_at_split(es, j, a, bar);
        lemma_cskip_chain(nodes, es, ids.drop_last(), hi, c, j);
        if x < hi {
            lemma_cskip_tree(nodes, es, x, c, j + a.len() + bar.len());
            assert(tdepth(nodes, x, c) == 0);
            lemma_skip_weaken(es, j + a.len() + bar.len(), g.len() as int, 0, c as nat);
        } else {
            lemma_skip_none(es, j + a.len() + bar.len());
            lemma_skip_weaken(es, j + a.len() + bar.len(), 0, 0, c as nat);
        }
        if bar.len() == 1 {
            lemma_at_one(es, j + a.len(), GTok::Bar);
            lemma_skip_elem(es, j + a.len());
        } else {
            lemma_skip_none(es, j + a.len());
            lemma_skip_weaken(es, j + a.len(), 0, 0, c as nat);
        }
        lemma_skip_join(es, j, a.len() as int, bar.len() as int, c as nat);
        lemma_skip_join(es, j, (a.len() + bar.len()) as int, g.len() as int, c as nat);
    } else {
        lemma_skip_none(es, j);
        lemma_skip_weaken(es, j, 0, 0, c as nat);
    }
}

// ---- Auto-possessification of alternatives and groups ----

/// What follows a repeat of `base`, greedy or not, from element `i` of
/// `es` on (a pattern's elements read as one outer group, [`wrap`]), lets
/// it be possessive: upstream's `compare_opcodes()` over the elements. A
/// piece apart from `base`, and when it is a repeat that may match
/// nothing, what follows it too; a `)` a greedy repeat, and what follows;
/// a `|` (the end of an alternative) on from its group's `)` ([`gcl`]); a
/// `(` each of its alternatives ([`gbars`]), and for an optional group
/// what follows its `)` too (upstream's `OP_BRAZERO`); `$` a `base` that
/// no character before it can end a line at ([`doll_apart`]), and `^`
/// never; the end a greedy repeat.
pub open spec fn gwalk(es: Seq<GTok>, base: Tok, greedy: bool, i: int) -> bool
    decreases es.len() - i, 1int,
{
    if 0 <= i < es.len() {
        match es[i] {
            GTok::P(t) => match t {
                Tok::Rep(b, min, _, _) => apart(base, *b) && (min > 0 || gwalk(es, base, greedy, i + 1)),
                _ => apart(base, t),
            },
            GTok::A(a) => a is Dollar && doll_apart(base),
            GTok::Close(_) => greedy && gwalk(es, base, greedy, i + 1),
            GTok::Bar => {
                let k = gcl(es, i + 1, 0);
                i < k <= es.len() && gwalk(es, base, greedy, k)
            },
            GTok::Open(_) => {
                let k = gclose(es, i);
                &&& gwalk(es, base, greedy, i + 1)
                &&& gbars(es, base, greedy, i + 1)
                &&& gopt(es, i) ==> i < k < es.len() && gwalk(es, base, greedy, k + 1)
            },
        }
    } else {
        greedy
    }
}

/// `c` is no vertical space: no character `$` may stand before.
pub open spec fn doll_free(c: u32) -> bool {
    !(0x0a <= c <= 0x0d) && c != 0x85 && c != 0x2028 && c != 0x2029
}

/// A repeat of `base` may be possessive before `$` (upstream's
/// `compare_opcodes()` with `OP_DOLL` next, outside `NEWLINE_NUL`): a
/// character, caseless or not, that is no vertical space, a class of one
/// such character (read as it), or `\d` (`autoposstab`); not `.` either
/// way, nor a class read as its bitmap.
pub open spec fn doll_apart(base: Tok) -> bool {
    match base {
        Tok::Char(c) => doll_free(c),
        Tok::CharI(x, y) => doll_free(x) && doll_free(y),
        Tok::Class(s) => s == cg_pcre2_syntax::subset::dig_set() || exists|c: u32| doll_free(c) && #[trigger] one_of(s, c),
        _ => false,
    }
}

/// `s` holds `c` and nothing else.
pub open spec fn one_of(s: ISet<u32>, c: u32) -> bool {
    &&& s.contains(c)
    &&& forall|d: u32| #[trigger] s.contains(d) ==> d == c
}

/// From element `j` on, inside a group: each later alternative of the
/// group, after its `|` ([`gnext`]), lets the repeat be possessive.
pub open spec fn gbars(es: Seq<GTok>, base: Tok, greedy: bool, j: int) -> bool
    decreases es.len() - j, 0int,
{
    let k = gnext(es, j, 0);
    if 0 <= j <= k < es.len() && es[k] is Bar {
        gwalk(es, base, greedy, k + 1) && gbars(es, base, greedy, k + 1)
    } else {
        true
    }
}

/// Auto-possessification makes element `t` of a pattern's elements `ts`
/// possessive: a repeat, not possessive already nor of a fixed count,
/// whose following elements let it be ([`gwalk`] from just after it in
/// [`wrap`]`(ts)`, where it is element `t + 1`).
pub open spec fn gchosen_at(ts: Seq<GTok>, t: int) -> bool {
    &&& 0 <= t < ts.len()
    &&& ts[t] matches GTok::P(Tok::Rep(b, min, max, g)) && g != cg_pcre2_syntax::ast::Greed::Possessive && max != Some(min)
        && max != Some(0u32) && gwalk(wrap(ts), *b, g == cg_pcre2_syntax::ast::Greed::Greedy, t + 2)
}

/// An element made possessive, if it is a repeat.
pub open spec fn gposs(e: GTok) -> GTok {
    match e {
        GTok::P(t) => GTok::P(cg_pcre2_syntax::subset::possessive(t)),
        _ => e,
    }
}

/// The elements `ts` after auto-possessification, when it is `on`: each
/// chosen repeat possessive ([`gchosen_at`]).
pub open spec fn gpossessed(ts: Seq<GTok>, on: bool) -> Seq<GTok> {
    Seq::new(ts.len(), |t: int| if on && gchosen_at(ts, t) { gposs(ts[t]) } else { ts[t] })
}

/// Two runs of elements, element by element a capturing `(` together,
/// have as many of them ([`ncap`]).
pub proof fn lemma_ncap_same(a: Seq<GTok>, b: Seq<GTok>)
    requires
        a.len() == b.len(),
        forall|t: int| 0 <= t < a.len() ==> (#[trigger] a[t] == GTok::Open(true)) == (b[t] == GTok::Open(true)),
    ensures
        ncap(a) == ncap(b),
    decreases a.len(),
{
    if a.len() > 0 {
        assert forall|t: int| 0 <= t < a.drop_last().len() implies (#[trigger] a.drop_last()[t] == GTok::Open(true)) == (b.drop_last()[t]
            == GTok::Open(true)) by {
            assert(a.drop_last()[t] == a[t] && b.drop_last()[t] == b[t]);
        }
        lemma_ncap_same(a.drop_last(), b.drop_last());
        assert(a.last() == a[a.len() - 1] && b.last() == b[b.len() - 1]);
    }
}

/// Auto-possessification keeps the capturing `(`s.
pub proof fn lemma_gpossessed_ncap(ts: Seq<GTok>, on: bool)
    ensures
        ncap(gpossessed(ts, on)) == ncap(ts),
{
    lemma_ncap_same(gpossessed(ts, on), ts);
}

/// How many of the elements `es` are repeats: repeated pieces, and the
/// `)?` of optional groups.
pub open spec fn nrep(es: Seq<GTok>) -> int
    decreases es.len(),
{
    if es.len() == 0 {
        0
    } else {
        nrep(es.drop_last()) + if (es.last() matches GTok::P(Tok::Rep(..))) || es.last() == GTok::Close(true) {
            1int
        } else {
            0int
        }
    }
}

/// [`nrep`] of two runs one after the other.
pub proof fn lemma_nrep_cat(x: Seq<GTok>, y: Seq<GTok>)
    ensures
        nrep(x + y) == nrep(x) + nrep(y),
        0 <= nrep(x) <= x.len(),
    decreases y.len(), x.len(),
{
    if y.len() > 0 {
        assert((x + y).drop_last() =~= x + y.drop_last());
        assert((x + y).last() == y.last());
        lemma_nrep_cat(x, y.drop_last());
    } else {
        assert(x + y =~= x);
        if x.len() > 0 {
            lemma_nrep_cat(x.drop_last(), y);
        }
    }
}

/// A scan [`gcl`] stops at or after where it starts.
pub proof fn lemma_gcl_ge(es: Seq<GTok>, j: int, d: nat)
    requires
        0 <= j,
    ensures
        j <= gcl(es, j, d) <= es.len() || (j > es.len() && gcl(es, j, d) == es.len()),
    decreases es.len() - j,
{
    if j < es.len() {
        match es[j] {
            GTok::Open(_) => lemma_gcl_ge(es, j + 1, d + 1),
            GTok::Close(_) => if d > 0 {
                lemma_gcl_ge(es, j + 1, (d - 1) as nat);
            },
            _ => lemma_gcl_ge(es, j + 1, d),
        }
    }
}

/// A scan [`gnext`] stops at or after where it starts.
pub proof fn lemma_gnext_ge(es: Seq<GTok>, j: int, d: nat)
    requires
        0 <= j,
    ensures
        j <= gnext(es, j, d) <= es.len() || (j > es.len() && gnext(es, j, d) == es.len()),
    decreases es.len() - j,
{
    if j < es.len() {
        match es[j] {
            GTok::Open(_) => lemma_gnext_ge(es, j + 1, d + 1),
            GTok::Close(_) => if d > 0 {
                lemma_gnext_ge(es, j + 1, (d - 1) as nat);
            },
            GTok::Bar => if d > 0 {
                lemma_gnext_ge(es, j + 1, d);
            },
            GTok::P(_) | GTok::A(_) => lemma_gnext_ge(es, j + 1, d),
        }
    }
}

// ---- The compiler on a pattern of alternatives and groups ----

/// `ir` is a pattern of alternatives and groups, capturing ones too
/// ([`cg_pcre2_syntax::subset::ir_is_cgseq`]), shorter than
/// [`subset::GSEQ_MAX`], its capturing groups numbered in the order of
/// their `(` ([`cg_pcre2_syntax::subset::ir_numbered`]), that the compiler
/// makes the program [`gprog`] of:
/// in the 8-bit library, outside UTF, with no class shape recorded but
/// two-character classes' and `\d`'s, and a caseless node no class and
/// outside UCP.
pub open spec fn gseq_ir<U: CodeUnit>(ir: &Ir) -> bool {
    &&& cg_pcre2_syntax::subset::ir_is_cgseq(ir)
    &&& cg_pcre2_syntax::subset::ir_cgtoks(ir).len() < subset::GSEQ_MAX
    &&& cg_pcre2_syntax::subset::ir_numbered(ir)
    &&& U::WIDTH == Width::W8
    &&& ir.options.compile & UTF == 0
    &&& cg_pcre2_syntax::subset::gshapes(ir.class_shapes@)
    &&& cg_pcre2_syntax::subset::shapes_ok(ir.nodes@, ir.class_shapes@)
    &&& forall|k: int| 0 <= k < ir.nodes@.len() ==> #[trigger] cg_pcre2_syntax::subset::case_node(ir, k)
}

/// The elements the program of `ir` reads: its own, as one outer group.
pub open spec fn ges(ir: &Ir) -> Seq<GTok> {
    wrap(cg_pcre2_syntax::subset::ir_cgtoks(ir))
}

/// The characters `cs` as elements.
pub open spec fn lit_els(cs: Seq<u32>) -> Seq<GTok> {
    Seq::new(cs.len(), |t: int| GTok::P(Tok::Char(cs[t])))
}

/// An instruction with its forward target not yet patched: a `Split`'s
/// second, a `Jump`'s.
pub open spec fn zt(x: Inst) -> Inst {
    match x {
        Inst::Split { first, .. } => Inst::Split { first, second: 0 },
        Inst::Jump(_) => Inst::Jump(0),
        y => y,
    }
}

/// Some `AltNext` task of `s`, or `LoopEnd` task of an optional group,
/// waits to patch the `Split` at `k`.
pub(crate) open spec fn psplit(s: Seq<Task>, k: int) -> bool
    decreases s.len(),
{
    s.len() > 0 && ((s.last() matches Task::AltNext { split, .. } && split as int == k) || (s.last() matches Task::LoopEnd(
        super::Loop::Optional { split, .. },
    ) && split as int == k) || psplit(s.drop_last(), k))
}

/// The instruction at `k` waits to be patched: an exit `Jump`, or a
/// `Split` an `AltNext` or `LoopEnd` task waits to patch.
pub(crate) open spec fn pend(s: Seq<Task>, ex: Seq<u32>, k: int) -> bool {
    ex.contains(k as u32) || psplit(s, k)
}

/// The `GroupExit` tasks of `s`: the groups open.
pub(crate) open spec fn ngx(s: Seq<Task>) -> nat
    decreases s.len(),
{
    if s.len() == 0 {
        0
    } else {
        ngx(s.drop_last()) + if s.last() is GroupExit {
            1nat
        } else {
            0nat
        }
    }
}

/// The exits `ex` from `base` to `eb` are the `Jump`s of an alternation
/// before `pc` whose code `f` jumps to `to`.
pub open spec fn exits_to(f: Seq<Inst>, ex: Seq<u32>, base: int, eb: int, pc: int, to: int) -> bool {
    &&& 0 <= base <= eb <= ex.len()
    &&& forall|q: int| base <= q < eb ==> (#[trigger] ex[q]) < pc && f[ex[q] as int] == Inst::Jump(to as u32)
}

/// What the tasks `s` still have to compile of the elements `es` of
/// `ir`, from `i` on, read from the top: with `fl`, each task's frame,
/// and the exits `ex` below `eb` of the alternations they finish, in the
/// program `f`. A `Node` reads its subtree of class `cls` (its nodes
/// from `lo`, [`cigw`]), after the `(` of the group it is the body of
/// when `op`, its capturing groups numbered by their `(`s ([`caps_at`]),
/// but for an optional group's ([`gopt_task`]), whose `)` is a `)?`; a
/// `LiteralRun` its characters; an `AltNext` the alternatives after its,
/// each after a `|`, of the alternation whose nodes start at `lo`, whose
/// `Split` before it is at `split` and waits for its `|`'s code; an
/// `AltEnd` nothing at the alternation's `)`; a `GroupExit` a group's
/// `)`; a `CaptureEnd` nothing, at its capturing group's `)`, which its
/// `GroupExit` reads; a `LoopEnd` nothing, just after an optional
/// group's `)?`, its `Split` the one at the group's `(`. Only the top
/// task (`t`) is a body after its group's `(`, an optional group, or a
/// capturing group's `GroupExit`, but for one just below its
/// `CaptureEnd`.
pub(crate) open spec fn gcover(
    ir: &Ir,
    es: Seq<GTok>,
    f: Seq<Inst>,
    ex: Seq<u32>,
    s: Seq<Task>,
    fl: Seq<(bool, int, int)>,
    i: int,
    eb: int,
    t: bool,
) -> bool
    decreases s.len(),
{
    let n = ir.nodes@;
    if s.len() == 0 || fl.len() != s.len() {
        s.len() == 0 && fl.len() == 0 && i == es.len() - 1 && eb == 0
    } else {
        let rest = s.drop_last();
        let rfl = fl.drop_last();
        let op = fl.last().0;
        let lo = fl.last().1;
        let cls = fl.last().2;
        match s.last() {
            Task::Node(id) => {
                let k = id.spec_index() as int;
                let o: int = if op { 1 } else { 0 };
                let g = cigt(n, k, cls);
                let e = i + o + g.len();
                &&& cigw(n, k, lo, cls)
                &&& (op ==> t && cls == 2 && 0 <= i < es.len() && es[i] is Open && e < es.len() && es[e] is Close)
                &&& (op && (es[i] == GTok::Open(true) || gopt(es, i)) ==> n[k].kind is Alternation)
                &&& if gopt_task(rest) {
                    &&& t && !op && (n[k].kind is Group || n[k].kind is Capture)
                    &&& at(es, i, g.drop_last()) && 0 < e <= es.len() && es[e - 1] == GTok::Close(true)
                } else {
                    at(es, i + o, g)
                }
                &&& caps_at(es, igcaps(n, k, cls), i + o, e)
                &&& (cg_pcre2_syntax::subset::cased_lit(&n[k]) || n[k].kind is Concat ==> !pchar(es, i + o - 1) && !pchar(es, e))
                &&& (n[k].kind is Alternation ==> op)
                &&& gcover(ir, es, f, ex, rest, rfl, e, eb, false)
            },
            Task::LiteralRun { node, start, end } => {
                let m = end - start;
                &&& subset::lit_task(ir, node, start, end)
                &&& m >= 2
                &&& at(es, i, lit_els(subset::task_chars(ir, node, start, end)))
                &&& !pchar(es, i - 1) && !pchar(es, i + m)
                &&& gcover(ir, es, f, ex, rest, rfl, i + m, eb, false)
            },
            Task::AltNext { node, index, split, base } => {
                let a = node.spec_index() as int;
                let bs = alts(ir, node);
                let r = carest(n, bs, index + 1, a);
                let hi = i + r.len();
                &&& cigw(n, a, lo, 2) && n[a].kind is Alternation
                &&& index + 1 < bs.len()
                &&& at(es, i, r) && hi < es.len() && es[hi] is Close
                &&& caps_at(es, fcaps(n, bs, index + 1, a, 1), i, hi)
                &&& 0 <= split < cpos(es, i)
                &&& f[split as int] == Inst::Split { first: (split + 1) as u32, second: (cpos(es, i) + 1) as u32 }
                &&& exits_to(f, ex, base as int, eb, cpos(es, i), cpos(es, hi))
                &&& gcover(ir, es, f, ex, rest, rfl, hi, base as int, false)
            },
            Task::AltEnd { base, then } => {
                &&& !then && 0 <= i < es.len() && es[i] is Close
                &&& exits_to(f, ex, base as int, eb, cpos(es, i), cpos(es, i))
                &&& gcover(ir, es, f, ex, rest, rfl, i, base as int, false)
            },
            Task::GroupExit => {
                &&& 0 <= i < es.len() && es[i] is Close
                &&& (gcap(es, i) ==> t)
                &&& gcover(ir, es, f, ex, rest, rfl, i + 1, eb, false)
            },
            Task::CaptureEnd { group, reg, .. } => {
                &&& 0 <= i < es.len() && es[i] is Close && gcap(es, i)
                &&& reg as int == gnr(es, gop(es, i)) && group as int == reg + 1
                &&& rest.len() > 0 && rest.last() is GroupExit
                &&& gcover(ir, es, f, ex, rest, rfl, i, eb, true)
            },
            Task::LoopEnd(l) => {
                let q = gop(es, i - 1);
                &&& l matches super::Loop::Optional { split, greedy } && greedy && split as int == cpos(es, q)
                &&& 0 < i < es.len() && es[i - 1] == GTok::Close(true)
                &&& 0 <= q < i - 1 && es[q] is Open && gclose(es, q) == i - 1
                &&& gcover(ir, es, f, ex, rest, rfl, i, eb, false)
            },
            _ => false,
        }
    }
}

/// The tasks `rest` below a task end with a `LoopEnd`: that task is an
/// optional group's.
pub(crate) open spec fn gopt_task(s: Seq<Task>) -> bool {
    s.len() > 0 && s.last() is LoopEnd
}

/// `p` has the side tables of a pattern of alternatives and groups'
/// program: `n` registers, and no lists, sets, verb names or callouts.
pub open spec fn gbare<U>(p: &Program<U>, n: int) -> bool {
    &&& p.regs == n
    &&& p.lists@.len() == 0
    &&& p.sets@.len() == 0
    &&& p.verb_names@.len() == 0
    &&& p.callouts@.len() == 0
}

/// The program's fields but its code, tables and registers: those it
/// starts with.
pub open spec fn same_but_regs<U>(p: &Program<U>, q: &Program<U>) -> bool {
    &&& q.captures == p.captures
    &&& q.names@ == p.names@
    &&& q.lists@ == p.lists@
    &&& q.sets@ == p.sets@
    &&& q.verb_names@ == p.verb_names@
    &&& q.callouts@ == p.callouts@
    &&& q.utf == p.utf
    &&& q.ucp == p.ucp
    &&& q.newline == p.newline
    &&& q.bsr == p.bsr
    &&& q.compile_options == p.compile_options
    &&& q.extra_options == p.extra_options
    &&& q.tables@ == p.tables@
}

/// The compiler's side state `b` is `a` but for the capturing groups
/// open and their starts.
pub(crate) open spec fn adv_kept(a: &super::adv::State, b: &super::adv::State) -> bool {
    &&& b.called == a.called
    &&& b.has_target == a.has_target
    &&& b.then_alt == a.then_alt
    &&& b.calls == a.calls
    &&& b.exits == a.exits
    &&& b.starts@.len() == a.starts@.len()
}

/// A compiler about to [`run`](Compiler::run) on a pattern of
/// alternatives and groups it makes [`gprog`] of ([`gseq_ir`]), with
/// nothing emitted yet.
pub(crate) open spec fn grun_start<U: CodeUnit>(c: Compiler<'_, U>) -> bool {
    &&& c.ir.wf()
    &&& gseq_ir::<U>(c.ir)
    &&& !c.prog.utf
    &&& c.prog.tables@ == crate::tables::default_block()
    &&& c.prog.insts@.len() == 0
    &&& c.prog.literals@.len() == 0
    &&& c.prog.classes@.len() == 0
    &&& c.prog.regs == 0
    &&& c.prog.captures == c.ir.captures
    &&& c.tasks@.len() == 0
    &&& super::none_called(&c.adv)
    &&& c.adv.then_alt@.len() == 0
    &&& c.adv.starts@.len() == c.ir.captures + 1
    &&& c.exits@.len() == 0
    &&& c.depth == 0
    &&& c.guard is None
}

/// One instruction of element `i`'s code is emitted, or more: the top
/// task is the body of a capturing or optional group at its `(`, an
/// alternation, whose `RegSavePos` or `Split` past the group is emitted
/// (both, for an optional capturing group, [`gtwo`]) and its
/// alternatives' `Split` not yet; an optional group's at its `(`, whose
/// `Split` past it is emitted ([`gopt_task`]); or a capturing group's
/// `GroupExit` at its `)`, whose `Capture` is emitted.
pub(crate) open spec fn ghalf(es: Seq<GTok>, s: Seq<Task>, fl: Seq<(bool, int, int)>, i: int) -> bool {
    &&& s.len() > 0 && fl.len() == s.len() && 0 <= i < es.len()
    &&& ((s.last() is Node && fl.last().0 && (es[i] == GTok::Open(true) || gopt(es, i))) || (s.last() is Node && gopt_task(
        s.drop_last(),
    )) || (s.last() is GroupExit && gcap(es, i)))
}

/// Two instructions of element `i`'s code are emitted: the top task is the
/// body of an optional capturing group at its `(`, an alternation, whose
/// `Split` past the group and `RegSavePos` are emitted and its
/// alternatives' `Split` not yet.
pub(crate) open spec fn gtwo(es: Seq<GTok>, s: Seq<Task>, fl: Seq<(bool, int, int)>, i: int) -> bool {
    &&& s.len() > 0 && fl.len() == s.len() && 0 <= i < es.len()
    &&& s.last() is Node && fl.last().0 && es[i] == GTok::Open(true) && gopt(es, i)
}

/// The register count `h` instructions into element `i`'s code adds to
/// the capturing `(`s before it: one once a capturing group's `(` has
/// emitted its `RegSavePos`, after the `Split` past it if it is optional.
pub(crate) open spec fn hreg(es: Seq<GTok>, i: int, h: int) -> int {
    if es[i] == GTok::Open(true) && h == if gopt(es, i) {
        2int
    } else {
        1int
    } {
        1
    } else {
        0
    }
}

/// Where [`run`](Compiler::run) is on a pattern of alternatives and
/// groups that `c0` started on, at element `i` and `h` instructions into
/// its code ([`ghalf`]), its tasks' frames `fl`: the code so far is the
/// program's ([`gcode`]) but for the targets still to patch ([`zt`],
/// [`pend`]); a register for each capturing group entered; the literal
/// and class tables are the elements' before `i`; the tasks cover the
/// rest ([`gcover`]); and a group is open for each `GroupExit`.
pub(crate) open spec fn gstate<U: CodeUnit>(c0: Compiler<'_, U>, c: Compiler<'_, U>, i: int, fl: Seq<(bool, int, int)>, h: int) -> bool {
    let es = ges(c0.ir);
    let f = gcode(es, es.len() as int);
    let insts = c.prog.insts@;
    &&& same_but_regs(&c0.prog, &c.prog)
    &&& c.prog.regs == gnr(es, i) + hreg(es, i, h)
    &&& adv_kept(&c0.adv, &c.adv)
    &&& c.ir == c0.ir
    &&& c.guard == c0.guard
    &&& 0 <= i < es.len()
    &&& (h >= 1) == ghalf(es, c.tasks@, fl, i)
    &&& (h == 2) == gtwo(es, c.tasks@, fl, i)
    &&& 0 <= h <= 2
    &&& insts.len() == cpos(es, i) + h
    &&& gagree(insts, f, cpos(es, i) + h, c.tasks@, c.exits@)
    &&& subset::lit_values(&c.prog) == glits(es, i)
    &&& subset::class_values(&c.prog) == gcls(es, i)
    &&& subset::plain_classes(&c.prog)
    &&& gcover(c0.ir, es, f, c.exits@, c.tasks@, fl, i, c.exits@.len() as int, true)
    &&& c.depth == ngx(c.tasks@)
}

/// The code `insts` is the program `f`'s up to `n`, but for the targets
/// still to patch ([`zt`], [`pend`]).
pub(crate) open spec fn gagree(insts: Seq<Inst>, f: Seq<Inst>, n: int, s: Seq<Task>, ex: Seq<u32>) -> bool {
    forall|k: int| 0 <= k < n ==> #[trigger] insts[k] == f[k] || (insts[k] == zt(f[k]) && pend(s, ex, k))
}

// ---- Lemmas of the compiler's state ----

/// [`gagree`] carried from `insts1` to `insts2`, `n1` to `n2`: each old
/// instruction kept (still waiting if it was) or made the program's, and
/// each new one the program's or one still to patch.
pub(crate) proof fn lemma_agree(
    insts1: Seq<Inst>,
    insts2: Seq<Inst>,
    f: Seq<Inst>,
    n1: int,
    n2: int,
    s1: Seq<Task>,
    ex1: Seq<u32>,
    s2: Seq<Task>,
    ex2: Seq<u32>,
)
    requires
        gagree(insts1, f, n1, s1, ex1),
        n1 <= n2,
        forall|k: int| 0 <= k < n1 ==> (#[trigger] insts2[k] == insts1[k] && (pend(s1, ex1, k) ==> pend(s2, ex2, k))) || insts2[k] == f[k],
        forall|k: int| n1 <= k < n2 ==> #[trigger] insts2[k] == f[k] || (insts2[k] == zt(f[k]) && pend(s2, ex2, k)),
    ensures
        gagree(insts2, f, n2, s2, ex2),
{
    assert forall|k: int| 0 <= k < n2 implies #[trigger] insts2[k] == f[k] || (insts2[k] == zt(f[k]) && pend(s2, ex2, k)) by {
        if k < n1 {
            assert(insts1[k] == f[k] || (insts1[k] == zt(f[k]) && pend(s1, ex1, k)));
        }
    }
}

/// A task pushed waits to patch its own `Split`, if any, and every
/// `Split` the others wait to.
pub(crate) proof fn lemma_psplit_push(s: Seq<Task>, t: Task, k: int)
    ensures
        psplit(s.push(t), k) == ((t matches Task::AltNext { split, .. } && split as int == k) || (t matches Task::LoopEnd(
            super::Loop::Optional { split, .. },
        ) && split as int == k) || psplit(s, k)),
{
    assert(s.push(t).drop_last() =~= s);
}

/// A task pushed that is no `GroupExit` opens no group.
pub(crate) proof fn lemma_ngx_push(s: Seq<Task>, t: Task)
    ensures
        ngx(s.push(t)) == ngx(s) + if t is GroupExit { 1nat } else { 0nat },
{
    assert(s.push(t).drop_last() =~= s);
}

/// [`gcover`] reads the exits only below `eb`.
pub(crate) proof fn lemma_gcover_ex(
    ir: &Ir,
    es: Seq<GTok>,
    f: Seq<Inst>,
    ex1: Seq<u32>,
    ex2: Seq<u32>,
    s: Seq<Task>,
    fl: Seq<(bool, int, int)>,
    i: int,
    eb: int,
    t: bool,
)
    requires
        gcover(ir, es, f, ex1, s, fl, i, eb, t),
        eb <= ex1.len(),
        eb <= ex2.len(),
        forall|q: int| 0 <= q < eb ==> #[trigger] ex1[q] == ex2[q],
    ensures
        gcover(ir, es, f, ex2, s, fl, i, eb, t),
    decreases s.len(),
{
    if s.len() > 0 && fl.len() == s.len() {
        let rest = s.drop_last();
        let rfl = fl.drop_last();
        let n = ir.nodes@;
        match s.last() {
            Task::Node(id) => {
                let k = id.spec_index() as int;
                let o: int = if fl.last().0 { 1 } else { 0 };
                let e = i + o + cigt(n, k, fl.last().2).len();
                lemma_gcover_ex(ir, es, f, ex1, ex2, rest, rfl, e, eb, false);
            },
            Task::LiteralRun { node, start, end } => {
                lemma_gcover_ex(ir, es, f, ex1, ex2, rest, rfl, i + (end - start), eb, false);
            },
            Task::AltNext { node, index, split, base } => {
                let r = cg_pcre2_syntax::subset::carest(n, alts(ir, node), index + 1, node.spec_index() as int);
                assert forall|q: int| base <= q < eb implies (#[trigger] ex2[q]) < cpos(es, i) && f[ex2[q] as int] == Inst::Jump(
                    cpos(es, i + r.len()) as u32,
                ) by {
                    assert(ex1[q] == ex2[q]);
                }
                lemma_gcover_ex(ir, es, f, ex1, ex2, rest, rfl, i + r.len(), base as int, false);
            },
            Task::AltEnd { base, then } => {
                assert forall|q: int| base <= q < eb implies (#[trigger] ex2[q]) < cpos(es, i) && f[ex2[q] as int] == Inst::Jump(
                    cpos(es, i) as u32,
                ) by {
                    assert(ex1[q] == ex2[q]);
                }
                lemma_gcover_ex(ir, es, f, ex1, ex2, rest, rfl, i, base as int, false);
            },
            Task::GroupExit => {
                lemma_gcover_ex(ir, es, f, ex1, ex2, rest, rfl, i + 1, eb, false);
            },
            Task::CaptureEnd { .. } => {
                lemma_gcover_ex(ir, es, f, ex1, ex2, rest, rfl, i, eb, true);
            },
            Task::LoopEnd(_) => {
                lemma_gcover_ex(ir, es, f, ex1, ex2, rest, rfl, i, eb, false);
            },
            _ => {},
        }
    }
}

/// What a [`gcover`] bounds: the position, the exits below `eb`, and
/// the groups open, at most the `)`s left.
pub(crate) proof fn lemma_gcover_bounds(
    ir: &Ir,
    es: Seq<GTok>,
    f: Seq<Inst>,
    ex: Seq<u32>,
    s: Seq<Task>,
    fl: Seq<(bool, int, int)>,
    i: int,
    eb: int,
    t: bool,
)
    requires
        gcover(ir, es, f, ex, s, fl, i, eb, t),
        es.len() > 0,
    ensures
        0 <= i < es.len(),
        0 <= eb <= ex.len() || (s.len() == 0 && eb == 0),
        ngx(s) + i <= es.len() - 1,
        fl.len() == s.len(),
    decreases s.len(),
{
    if s.len() > 0 && fl.len() == s.len() {
        let rest = s.drop_last();
        let rfl = fl.drop_last();
        let n = ir.nodes@;
        match s.last() {
            Task::Node(id) => {
                let k = id.spec_index() as int;
                let o: int = if fl.last().0 { 1 } else { 0 };
                let e = i + o + cigt(n, k, fl.last().2).len();
                lemma_gcover_bounds(ir, es, f, ex, rest, rfl, e, eb, false);
            },
            Task::LiteralRun { node, start, end } => {
                lemma_gcover_bounds(ir, es, f, ex, rest, rfl, i + (end - start), eb, false);
            },
            Task::AltNext { node, index, split, base } => {
                let r = cg_pcre2_syntax::subset::carest(n, alts(ir, node), index + 1, node.spec_index() as int);
                lemma_gcover_bounds(ir, es, f, ex, rest, rfl, i + r.len(), base as int, false);
            },
            Task::AltEnd { base, then } => {
                lemma_gcover_bounds(ir, es, f, ex, rest, rfl, i, base as int, false);
            },
            Task::GroupExit => {
                lemma_gcover_bounds(ir, es, f, ex, rest, rfl, i + 1, eb, false);
            },
            Task::CaptureEnd { .. } => {
                lemma_gcover_bounds(ir, es, f, ex, rest, rfl, i, eb, true);
            },
            Task::LoopEnd(_) => {
                lemma_gcover_bounds(ir, es, f, ex, rest, rfl, i, eb, false);
            },
            _ => {},
        }
    }
}

/// A cover whose top task is not the top of the stack covers it as the
/// top too, and its top task is no body after its group's `(` nor a
/// capturing group's `GroupExit` ([`ghalf`]).
pub(crate) proof fn lemma_gcover_top(
    ir: &Ir,
    es: Seq<GTok>,
    f: Seq<Inst>,
    ex: Seq<u32>,
    s: Seq<Task>,
    fl: Seq<(bool, int, int)>,
    i: int,
    eb: int,
)
    requires
        gcover(ir, es, f, ex, s, fl, i, eb, false),
    ensures
        gcover(ir, es, f, ex, s, fl, i, eb, true),
        !ghalf(es, s, fl, i),
        !gtwo(es, s, fl, i),
{
}

/// The literal and class tables before element `n` of a pattern's
/// elements, which open with its outer `(`, have fewer entries than
/// elements, and its code at most three instructions an element.
pub(crate) proof fn lemma_gtables_bound(es: Seq<GTok>, n: int)
    requires
        es.len() > 0,
        es[0] is Open,
        1 <= n <= es.len(),
    ensures
        gnl(es, n) <= n - 1,
        gnc(es, n) <= n - 1,
        cpos(es, n) <= 3 * n,
    decreases n,
{
    lemma_gcode_len(es, n);
    assert(gnl(es, 0) == 0 && gnc(es, 0) == 0);
    assert(!lit_start(es, 0));
    if n > 1 {
        lemma_gtables_bound(es, n - 1);
        if let GTok::P(t) = es[n - 1] {
            assert(tok_classes(t).len() <= 1);
        }
    }
}

/// The pattern's capturing groups ([`gseq_ir`]) are as many as the
/// capturing `(`s among its elements, all inside the outer group.
pub(crate) proof fn lemma_gcaps_count<U: CodeUnit>(ir: &Ir)
    requires
        gseq_ir::<U>(ir),
    ensures
        gnr(ges(ir), 1) == 0,
        gnr(ges(ir), ges(ir).len() - 1) == ir.captures,
        gnr(ges(ir), ges(ir).len() as int) == ir.captures,
        ncap(cg_pcre2_syntax::subset::ir_cgtoks(ir)) == ir.captures,
{
    let ts = cg_pcre2_syntax::subset::ir_cgtoks(ir);
    let es = ges(ir);
    assert(es[0] == GTok::Open(false));
    cg_pcre2_syntax::subset::lemma_igcaps_len(ir.nodes@, ir.root.spec_index() as int, 0, 2);
    assert(es.subrange(1, 1 + ts.len() as int) =~= ts);
    lemma_gnr_at(es, 1, ts);
    assert(gnr(es, 0) == 0);
    assert(gnr(es, 1) == 0);
    assert(es[es.len() - 1] == GTok::Close(false));
}

/// An IR subtree read as a body is one read as an alternative but for an
/// `Alternation`, and one read as a piece but for a `Concat` too, of the
/// same elements.
pub(crate) proof fn lemma_igw_class(nodes: Seq<ir::Node>, k: int, lo: int, c: int)
    requires
        cigw(nodes, k, lo, c),
    ensures
        0 <= lo <= k < nodes.len(),
        c == 0 ==> !(nodes[k].kind is Concat) && !(nodes[k].kind is Alternation),
        c == 1 ==> !(nodes[k].kind is Alternation),
        c >= 1 && !(nodes[k].kind is Concat) && !(nodes[k].kind is Alternation) ==> cigw(nodes, k, lo, 0)
            && cigt(nodes, k, c) == cigt(nodes, k, 0) && igcaps(nodes, k, c) == igcaps(nodes, k, 0),
        c == 2 && !(nodes[k].kind is Alternation) ==> cigw(nodes, k, lo, 1) && cigt(nodes, k, 2) == cigt(nodes, k, 1)
            && igcaps(nodes, k, 2) == igcaps(nodes, k, 1),
{
    reveal_with_fuel(cigw, 3);
    reveal_with_fuel(cigt, 3);
    reveal_with_fuel(igcaps, 3);
    cg_pcre2_syntax::subset::lemma_ir_dig(&nodes[k]);
    if c == 2 && !(nodes[k].kind is Alternation) {
        if !(nodes[k].kind is Concat) {
            assert(cigw(nodes, k, lo, 1));
        }
    }
}

/// `mid` is `top` with `task` popped.
pub(crate) open spec fn popped<U: CodeUnit>(top: Compiler<'_, U>, mid: Compiler<'_, U>, task: Task) -> bool {
    &&& top.tasks@ == mid.tasks@.push(task)
    &&& mid.prog == top.prog
    &&& mid.adv == top.adv
    &&& mid.depth == top.depth
    &&& mid.exits == top.exits
    &&& mid.ir == top.ir
    &&& mid.guard == top.guard
}

/// The `(` at `i` of a group that does not capture and is not optional,
/// whose body, its elements `g` from `i + 1` on and its `)` just after,
/// has no `|` of its own: it compiles to nothing and adds no table entry.
pub(crate) proof fn lemma_open_plain(es: Seq<GTok>, i: int, g: Seq<GTok>)
    requires
        0 <= i,
        i + 1 + g.len() < es.len(),
        es[i] == GTok::Open(false),
        !gopt(es, i),
        es[i + 1 + g.len()] is Close,
        nskip(es, i + 1, g.len() as int, 0),
    ensures
        !galt(es, i),
        esize(es, i) == 0,
        ecode(es, i) == Seq::<Inst>::empty(),
        cpos(es, i + 1) == cpos(es, i),
        gnl(es, i + 1) == gnl(es, i),
        gnc(es, i + 1) == gnc(es, i),
        glits(es, i + 1) == glits(es, i),
        gcls(es, i + 1) == gcls(es, i),
{
    assert(gnext(es, i + 1, 0) == gnext(es, i + 1 + g.len(), 0));
    assert(nxt(es, i) == i + 1 + g.len());
    assert(!pchar(es, i));
    assert(glits(es, i + 1) =~= glits(es, i));
    assert(gcls(es, i + 1) =~= gcls(es, i));
}

/// The one element of a piece that is an item or a repeat, its node `k`
/// read as class `c` ([`cigw`]): its token, which a node of the
/// sequences compiles ([`cg_pcre2_syntax::subset::ir_pitem`]).
pub(crate) proof fn lemma_piece_elem<U: CodeUnit>(ir: &Ir, k: int, lo: int, c: int)
    requires
        gseq_ir::<U>(ir),
        cigw(ir.nodes@, k, lo, c),
        !(ir.nodes@[k].kind is Concat) && !(ir.nodes@[k].kind is Alternation) && !(ir.nodes@[k].kind is Group)
            && !(ir.nodes@[k].kind is Capture) && !(ir.nodes@[k].kind is Assertion),
        !cg_pcre2_syntax::subset::igopt_at(ir.nodes@, k),
    ensures
        cigt(ir.nodes@, k, c) == seq![GTok::P(cg_pcre2_syntax::subset::inode_tok(ir.nodes@, k))],
        cg_pcre2_syntax::subset::ir_pitem(ir, k),
        (cg_pcre2_syntax::subset::inode_tok(ir.nodes@, k) is Char) == cg_pcre2_syntax::subset::cased_lit(&ir.nodes@[k]),
        tdepth(ir.nodes@, k, c) == 0,
{
    let n = ir.nodes@;
    lemma_igw_class(n, k, lo, c);
    if n[k].kind is Repeat {
        cg_pcre2_syntax::subset::lemma_gitem_item(&n[k - 1]);
        assert(cg_pcre2_syntax::subset::case_node(ir, k - 1));
    } else {
        cg_pcre2_syntax::subset::lemma_gitem_item(&n[k]);
    }
}

/// What a popped `Node` task needs to meet no error but for want of
/// memory ([`Compiler::enter`]).
#[verifier::spinoff_prover]
pub(crate) proof fn lemma_g_pre_node<U: CodeUnit>(
    c0: Compiler<'_, U>,
    top: Compiler<'_, U>,
    mid: Compiler<'_, U>,
    id: NodeId,
    i: int,
    fl: Seq<(bool, int, int)>,
    h: int,
)
    requires
        grun_start(c0),
        gstate(c0, top, i, fl, h),
        popped(top, mid, Task::Node(id)),
    ensures
        id.spec_index() < mid.ir.nodes@.len(),
        mid.prog.insts@.len() + 2 < subset::CODE_MAX,
        super::item_ok(mid),
        !(mid.ir.nodes@[id.spec_index() as int].kind is Concat) && !(mid.ir.nodes@[id.spec_index() as int].kind is Alternation)
            && !(mid.ir.nodes@[id.spec_index() as int].kind is Group) && !(mid.ir.nodes@[id.spec_index() as int].kind is Capture)
            && !(mid.ir.nodes@[id.spec_index() as int].kind is Assertion)
            && !cg_pcre2_syntax::subset::igopt_at(mid.ir.nodes@, id.spec_index() as int) ==> super::run_node(mid.ir, id),
        mid.ir.nodes@[id.spec_index() as int].kind is Concat || mid.ir.nodes@[id.spec_index() as int].kind is Alternation
            || mid.ir.nodes@[id.spec_index() as int].kind is Group || mid.ir.nodes@[id.spec_index() as int].kind is Capture
            || mid.ir.nodes@[id.spec_index() as int].kind is Assertion
            || cg_pcre2_syntax::subset::igopt_at(mid.ir.nodes@, id.spec_index() as int) ==> super::gnode_ready(mid, id),
        h >= 1 ==> mid.ir.nodes@[id.spec_index() as int].kind is Alternation || ((mid.ir.nodes@[id.spec_index() as int].kind is Group
            || mid.ir.nodes@[id.spec_index() as int].kind is Capture) && gopt_task(mid.tasks@)),
        gopt_task(mid.tasks@) ==> h == 1,
{
    let ir = c0.ir;
    let n = ir.nodes@;
    let es = ges(ir);
    let f = gcode(es, es.len() as int);
    let k = id.spec_index() as int;
    let op = fl.last().0;
    let lo = fl.last().1;
    let cls = fl.last().2;
    let o: int = if op { 1 } else { 0 };
    assert(top.tasks@.last() == Task::Node(id));
    assert(top.tasks@.drop_last() =~= mid.tasks@);
    lemma_gcover_bounds(ir, es, f, top.exits@, top.tasks@, fl, i, top.exits@.len() as int, true);
    if i >= 1 {
        lemma_gtables_bound(es, i);
    }
    lemma_gcode_len(es, i);
    lemma_gtables_len(es, i);
    assert(subset::class_values(&top.prog).len() == top.prog.classes@.len());
    lemma_igw_class(n, k, lo, cls);
    if !(n[k].kind is Concat) && !(n[k].kind is Alternation) && !(n[k].kind is Group) && !(n[k].kind is Capture)
        && !(n[k].kind is Assertion) && !cg_pcre2_syntax::subset::igopt_at(n, k) {
        lemma_piece_elem::<U>(ir, k, lo, cls);
    }
    if n[k].kind is Assertion {
        assert(cigw(n, k, lo, 0));
    }
    if n[k].kind is Group || n[k].kind is Capture {
        lemma_ngx_push(mid.tasks@, Task::Node(id));
    }
    if let ir::NodeKind::Capture { group, child } = n[k].kind {
        // Its number, one more than the capturing `(`s before it, is at
        // most the pattern's count; its start register is the next.
        let p = i + o;
        let b = cigt(n, k - 1, 2);
        let g = cigt(n, k, cls);
        assert(g == seq![GTok::Open(true)] + b + seq![GTok::Close(false)]);
        if gopt_task(mid.tasks@) {
            // An optional group's: its elements but the `)?` from `i`.
            assert(g.drop_last() =~= seq![GTok::Open(true)] + b);
            lemma_at_split(es, p, seq![GTok::Open(true)], b);
        } else {
            lemma_at_split(es, p, seq![GTok::Open(true)] + b, seq![GTok::Close(false)]);
            lemma_at_split(es, p, seq![GTok::Open(true)], b);
        }
        lemma_at_one(es, p, GTok::Open(true));
        assert(igcaps(n, k, cls) == seq![group] + igcaps(n, k - 1, 2));
        lemma_caps_first(es, group, igcaps(n, k - 1, 2), p, p + g.len());
        lemma_gnr_mono(es, p + 1, p + g.len());
        lemma_gnr_mono(es, p + g.len(), es.len() as int);
        lemma_gnr_mono(es, 0, i);
        lemma_gcaps_count::<U>(ir);
    }
    if let ir::NodeKind::Alternation(bs) = n[k].kind {
        assert(cigw(n, k, lo, 2));
    }
    if let ir::NodeKind::Concat(items) = n[k].kind {
        assert(cigw(n, k, lo, 1));
    }
}

/// A `Node` task of an item or a repeat moves [`gstate`] on past its
/// element: its `(` first, if it is a group's body, then its token's
/// code ([`super::entered_run`]).
#[verifier::spinoff_prover]
pub(crate) proof fn lemma_g_item<U: CodeUnit>(
    c0: Compiler<'_, U>,
    top: Compiler<'_, U>,
    mid: Compiler<'_, U>,
    c: Compiler<'_, U>,
    id: NodeId,
    i: int,
    fl: Seq<(bool, int, int)>,
) -> (j: int)
    requires
        grun_start(c0),
        gstate(c0, top, i, fl, 0),
        popped(top, mid, Task::Node(id)),
        !(c0.ir.nodes@[id.spec_index() as int].kind is Concat) && !(c0.ir.nodes@[id.spec_index() as int].kind is Alternation)
            && !(c0.ir.nodes@[id.spec_index() as int].kind is Group)
            && !(c0.ir.nodes@[id.spec_index() as int].kind is Capture)
            && !(c0.ir.nodes@[id.spec_index() as int].kind is Assertion),
        !cg_pcre2_syntax::subset::igopt_at(c0.ir.nodes@, id.spec_index() as int),
        super::entered_run(mid, c, id),
        c.ir == mid.ir,
    ensures
        gstate(c0, c, j, fl.drop_last(), 0),
{
    let ir = c0.ir;
    let n = ir.nodes@;
    let es = ges(ir);
    let f = gcode(es, es.len() as int);
    let k = id.spec_index() as int;
    let op = fl.last().0;
    let lo = fl.last().1;
    let cls = fl.last().2;
    let o: int = if op { 1 } else { 0 };
    assert(top.tasks@.last() == Task::Node(id));
    assert(top.tasks@.drop_last() =~= mid.tasks@);
    lemma_g_pre_node(c0, top, mid, id, i, fl, 0);
    lemma_piece_elem::<U>(ir, k, lo, cls);
    let t = cg_pcre2_syntax::subset::inode_tok(n, k);
    let g = cigt(n, k, cls);
    let p = i + o;
    let j = p + 1;
    lemma_at_one(es, p, GTok::P(t));
    lemma_gcover_bounds(ir, es, f, top.exits@, mid.tasks@, fl.drop_last(), j, top.exits@.len() as int, false);
    if op {
        lemma_cskip_tree(n, es, k, cls, p);
        lemma_open_plain(es, i, g);
    }
    // The element's code: its token's, neither inside a run nor
    // starting one.
    assert(!(pchar(es, p - 1) && t is Char));
    assert(!lit_start(es, p));
    let nc = top.prog.classes@.len() as int;
    lemma_gtables_len(es, p);
    assert(subset::class_values(&top.prog).len() == top.prog.classes@.len());
    assert(gnc(es, p) == nc);
    assert(ecode(es, p) == tok_code(t, nc));
    lemma_ecode_len(es, p);
    lemma_gcode_prefix(es, p, es.len() as int);
    lemma_gcode_len(es, es.len() as int);
    assert(c.prog.insts@ == top.prog.insts@ + tok_code(t, nc));
    assert(cpos(es, j) == cpos(es, i) + tok_code(t, nc).len());
    lemma_psplit_push(mid.tasks@, Task::Node(id), 0);
    assert forall|q: int| 0 <= q < cpos(es, i) implies (#[trigger] c.prog.insts@[q] == top.prog.insts@[q] && (pend(
        top.tasks@,
        top.exits@,
        q,
    ) ==> pend(c.tasks@, c.exits@, q))) || c.prog.insts@[q] == f[q] by {
        lemma_psplit_push(mid.tasks@, Task::Node(id), q);
    }
    assert forall|q: int| cpos(es, i) <= q < cpos(es, j) implies #[trigger] c.prog.insts@[q] == f[q] || (c.prog.insts@[q] == zt(
        f[q],
    ) && pend(c.tasks@, c.exits@, q)) by {
        assert(c.prog.insts@[q] == tok_code(t, nc)[q - cpos(es, i)]);
        assert(f[cpos(es, p) + (q - cpos(es, p))] == ecode(es, p)[q - cpos(es, p)]);
    }
    lemma_agree(top.prog.insts@, c.prog.insts@, f, cpos(es, i), cpos(es, j), top.tasks@, top.exits@, c.tasks@, c.exits@);
    assert(glits(es, j) == glits(es, p));
    assert(gcls(es, j) == gcls(es, p) + tok_classes(t));
    lemma_ngx_push(mid.tasks@, Task::Node(id));
    assert(gnr(es, j) == gnr(es, i));
    lemma_gcover_top(ir, es, f, c.exits@, c.tasks@, fl.drop_last(), j, c.exits@.len() as int);
    j
}

/// A `Node` task of `^` or `$` moves [`gstate`] on past its element: its
/// `(` first, if it is a group's body, then its `Assert`
/// ([`super::gentered`]), with no table entry.
#[verifier::spinoff_prover]
pub(crate) proof fn lemma_g_anc<U: CodeUnit>(
    c0: Compiler<'_, U>,
    top: Compiler<'_, U>,
    mid: Compiler<'_, U>,
    c: Compiler<'_, U>,
    id: NodeId,
    i: int,
    fl: Seq<(bool, int, int)>,
) -> (j: int)
    requires
        grun_start(c0),
        gstate(c0, top, i, fl, 0),
        popped(top, mid, Task::Node(id)),
        c0.ir.nodes@[id.spec_index() as int].kind is Assertion,
        super::gentered(mid, c, id),
        c.ir == mid.ir,
    ensures
        gstate(c0, c, j, fl.drop_last(), 0),
{
    let ir = c0.ir;
    let n = ir.nodes@;
    let es = ges(ir);
    let f = gcode(es, es.len() as int);
    let k = id.spec_index() as int;
    let op = fl.last().0;
    let lo = fl.last().1;
    let cls = fl.last().2;
    let o: int = if op { 1 } else { 0 };
    assert(top.tasks@.last() == Task::Node(id));
    assert(top.tasks@.drop_last() =~= mid.tasks@);
    lemma_g_pre_node(c0, top, mid, id, i, fl, 0);
    lemma_igw_class(n, k, lo, cls);
    assert(cigw(n, k, lo, 0));
    let a = n[k].kind->Assertion_0;
    let g = cigt(n, k, cls);
    assert(g == seq![GTok::A(a)]);
    assert(tdepth(n, k, cls) == 0);
    let p = i + o;
    let j = p + 1;
    lemma_at_one(es, p, GTok::A(a));
    lemma_gcover_bounds(ir, es, f, top.exits@, mid.tasks@, fl.drop_last(), j, top.exits@.len() as int, false);
    if op {
        lemma_cskip_tree(n, es, k, cls, p);
        lemma_open_plain(es, i, g);
    }
    let ins = Inst::Assert(vm_anc(a));
    assert(ecode(es, p) == seq![ins]);
    lemma_ecode_len(es, p);
    lemma_gcode_prefix(es, p, es.len() as int);
    lemma_gcode_len(es, es.len() as int);
    assert(c.prog.insts@ == top.prog.insts@.push(ins));
    assert(cpos(es, j) == cpos(es, i) + 1);
    lemma_psplit_push(mid.tasks@, Task::Node(id), 0);
    assert forall|q: int| 0 <= q < cpos(es, i) implies (#[trigger] c.prog.insts@[q] == top.prog.insts@[q] && (pend(
        top.tasks@,
        top.exits@,
        q,
    ) ==> pend(c.tasks@, c.exits@, q))) || c.prog.insts@[q] == f[q] by {
        lemma_psplit_push(mid.tasks@, Task::Node(id), q);
    }
    assert forall|q: int| cpos(es, i) <= q < cpos(es, j) implies #[trigger] c.prog.insts@[q] == f[q] || (c.prog.insts@[q] == zt(
        f[q],
    ) && pend(c.tasks@, c.exits@, q)) by {
        assert(q == cpos(es, p));
        assert(f[cpos(es, p) + 0] == ecode(es, p)[0]);
    }
    lemma_agree(top.prog.insts@, c.prog.insts@, f, cpos(es, i), cpos(es, j), top.tasks@, top.exits@, c.tasks@, c.exits@);
    assert(!lit_start(es, p));
    assert(glits(es, j) =~= glits(es, p));
    assert(gcls(es, j) =~= gcls(es, p));
    assert(subset::class_values(&c.prog) =~= subset::class_values(&top.prog));
    assert(subset::lit_values(&c.prog) =~= subset::lit_values(&top.prog));
    lemma_ngx_push(mid.tasks@, Task::Node(id));
    assert(gnr(es, j) == gnr(es, i));
    lemma_gcover_top(ir, es, f, c.exits@, c.tasks@, fl.drop_last(), j, c.exits@.len() as int);
    j
}

/// Literal characters open no capturing group.
pub(crate) proof fn lemma_lit_ncap(cs: Seq<u32>)
    ensures
        ncap(lit_els(cs)) == 0,
    decreases cs.len(),
{
    if cs.len() > 0 {
        assert(lit_els(cs).drop_last() =~= lit_els(cs.drop_last()));
        lemma_lit_ncap(cs.drop_last());
    }
}

/// A run of literal characters `cs`, two or more, at `i`, with none just
/// before or after it: its first compiles to the run's `Literal`, the
/// others to nothing, and it adds one literal table entry, `cs`.
pub(crate) proof fn lemma_lit_run(es: Seq<GTok>, i: int, cs: Seq<u32>)
    requires
        cs.len() >= 2,
        at(es, i, lit_els(cs)),
        !pchar(es, i - 1),
        !pchar(es, i + cs.len()),
    ensures
        lit_start(es, i),
        ecode(es, i) == seq![Inst::Literal(gnl(es, i) as u32)],
        esize(es, i) == 1,
        cpos(es, i + cs.len()) == cpos(es, i) + 1,
        gnl(es, i + cs.len()) == gnl(es, i) + 1,
        gnc(es, i + cs.len()) == gnc(es, i),
        glits(es, i + cs.len()) == glits(es, i).push(cs),
        gcls(es, i + cs.len()) == gcls(es, i),
{
    let m = cs.len() as int;
    assert forall|t: int| 0 <= t < m implies #[trigger] es[i + t] == GTok::P(Tok::Char(cs[t])) by {
        assert(es.subrange(i, i + m)[t] == lit_els(cs)[t]);
    }
    assert(es[i + 0] == GTok::P(Tok::Char(cs[0])));
    assert(es[i + 1] == GTok::P(Tok::Char(cs[1])));
    assert(pchar(es, i) && pchar(es, i + 1));
    lemma_run_chars(es, i, cs, 0);
    assert(cs.subrange(0, m) =~= cs);
    lemma_lit_rest(es, i, cs, m);
}

/// [`lemma_lit_run`] up to `t` characters into the run.
pub(crate) proof fn lemma_lit_rest(es: Seq<GTok>, i: int, cs: Seq<u32>, t: int)
    requires
        cs.len() >= 2,
        1 <= t <= cs.len(),
        forall|u: int| 0 <= u < cs.len() ==> #[trigger] es[i + u] == GTok::P(Tok::Char(cs[u])),
        0 <= i,
        i + cs.len() <= es.len(),
        !pchar(es, i - 1),
        run_chars(es, i) == cs,
    ensures
        cpos(es, i + t) == cpos(es, i) + 1,
        gnl(es, i + t) == gnl(es, i) + 1,
        gnc(es, i + t) == gnc(es, i),
        glits(es, i + t) == glits(es, i).push(cs),
        gcls(es, i + t) == gcls(es, i),
    decreases t,
{
    assert(es[i + 0] == GTok::P(Tok::Char(cs[0])));
    assert(es[i + 1] == GTok::P(Tok::Char(cs[1])));
    assert(pchar(es, i) && pchar(es, i + 1));
    if t == 1 {
        assert(lit_start(es, i));
        assert(gcls(es, i + 1) =~= gcls(es, i));
    } else {
        lemma_lit_rest(es, i, cs, t - 1);
        assert(es[i + (t - 2)] == GTok::P(Tok::Char(cs[t - 2])));
        assert(es[i + (t - 1)] == GTok::P(Tok::Char(cs[t - 1])));
        assert(pchar(es, i + t - 2) && pchar(es, i + t - 1));
        assert(!lit_start(es, i + t - 1));
        assert(glits(es, i + t) =~= glits(es, i + t - 1));
        assert(gcls(es, i + t) =~= gcls(es, i + t - 1));
    }
}

/// The characters of the run at `i + t` on, of a run `cs` at `i` with
/// no literal character just after it, are `cs`'s from `t` on.
pub(crate) proof fn lemma_run_chars(es: Seq<GTok>, i: int, cs: Seq<u32>, t: int)
    requires
        0 <= t <= cs.len(),
        at(es, i, lit_els(cs)),
        !pchar(es, i + cs.len()),
    ensures
        run_chars(es, i + t) == cs.subrange(t, cs.len() as int),
    decreases cs.len() - t,
{
    if t < cs.len() {
        assert(es.subrange(i, i + cs.len())[t] == lit_els(cs)[t]);
        assert(es[i + t] == GTok::P(Tok::Char(cs[t])));
        lemma_run_chars(es, i, cs, t + 1);
        assert(cs.subrange(t, cs.len() as int) =~= seq![cs[t]] + cs.subrange(t + 1, cs.len() as int));
    } else {
        assert(cs.subrange(t, cs.len() as int) =~= Seq::<u32>::empty());
    }
}

/// A `LiteralRun` task moves [`gstate`] on past its characters: their
/// `Literal`, the literal table's next entry ([`super::ran_literal`]).
#[verifier::spinoff_prover]
pub(crate) proof fn lemma_g_lit<U: CodeUnit>(
    c0: Compiler<'_, U>,
    top: Compiler<'_, U>,
    mid: Compiler<'_, U>,
    c: Compiler<'_, U>,
    node: NodeId,
    start: usize,
    end: usize,
    i: int,
    fl: Seq<(bool, int, int)>,
) -> (j: int)
    requires
        grun_start(c0),
        gstate(c0, top, i, fl, 0),
        popped(top, mid, Task::LiteralRun { node, start, end }),
        super::ran_literal(mid, c, node, start, end),
        c.ir == mid.ir,
    ensures
        gstate(c0, c, j, fl.drop_last(), 0),
        subset::lit_task(mid.ir, node, start, end),
{
    let ir = c0.ir;
    let es = ges(ir);
    let f = gcode(es, es.len() as int);
    let t = Task::LiteralRun { node, start, end };
    assert(top.tasks@.last() == t);
    assert(top.tasks@.drop_last() =~= mid.tasks@);
    let cs = subset::task_chars(ir, node, start, end);
    let m = end - start;
    lemma_at_split(es, i, lit_els(cs), Seq::empty());
    assert(lit_els(cs).len() == cs.len());
    assert(cs.len() == m) by {
        if let ir::NodeKind::Concat(items) = &ir.nodes@[node.spec_index() as int].kind {
            assert(cs.len() == end - start);
        }
    }
    lemma_lit_run(es, i, cs);
    let j = i + m;
    lemma_gcover_bounds(ir, es, f, top.exits@, mid.tasks@, fl.drop_last(), j, top.exits@.len() as int, false);
    lemma_gtables_len(es, i);
    assert(subset::lit_values(&top.prog).len() == top.prog.literals@.len());
    lemma_gcode_prefix(es, i, es.len() as int);
    lemma_gcode_len(es, es.len() as int);
    lemma_ecode_len(es, i);
    assert forall|q: int| 0 <= q < cpos(es, i) implies (#[trigger] c.prog.insts@[q] == top.prog.insts@[q] && (pend(
        top.tasks@,
        top.exits@,
        q,
    ) ==> pend(c.tasks@, c.exits@, q))) || c.prog.insts@[q] == f[q] by {
        lemma_psplit_push(mid.tasks@, t, q);
    }
    assert forall|q: int| cpos(es, i) <= q < cpos(es, j) implies #[trigger] c.prog.insts@[q] == f[q] || (c.prog.insts@[q] == zt(
        f[q],
    ) && pend(c.tasks@, c.exits@, q)) by {
        assert(q == cpos(es, i));
        assert(f[cpos(es, i) + 0] == ecode(es, i)[0]);
    }
    lemma_agree(top.prog.insts@, c.prog.insts@, f, cpos(es, i), cpos(es, j), top.tasks@, top.exits@, c.tasks@, c.exits@);
    let l = top.prog.literals@.len() as int;
    assert(subset::lit_values(&c.prog) =~= subset::lit_values(&top.prog).push(cs)) by {
        assert(subset::lit_values(&c.prog)[l] == subset::unit_values(c.prog.literals@[l]@));
    }
    assert(subset::class_values(&c.prog) =~= subset::class_values(&top.prog));
    lemma_ngx_push(mid.tasks@, t);
    lemma_lit_ncap(cs);
    lemma_gnr_at(es, i, lit_els(cs));
    lemma_gcover_top(ir, es, f, c.exits@, c.tasks@, fl.drop_last(), j, c.exits@.len() as int);
    j
}

/// A `GroupExit` task moves [`gstate`] on past its group's `)`, the
/// group closed: the `)` compiles to nothing, or, for a capturing group,
/// to the `Capture` its `CaptureEnd` emitted (`h`).
#[verifier::spinoff_prover]
pub(crate) proof fn lemma_g_gexit<U: CodeUnit>(
    c0: Compiler<'_, U>,
    top: Compiler<'_, U>,
    mid: Compiler<'_, U>,
    c: Compiler<'_, U>,
    i: int,
    fl: Seq<(bool, int, int)>,
    h: int,
) -> (j: int)
    requires
        grun_start(c0),
        gstate(c0, top, i, fl, h),
        popped(top, mid, Task::GroupExit),
        c == (Compiler { depth: (mid.depth - 1) as u32, ..mid }),
    ensures
        mid.depth > 0,
        gstate(c0, c, j, fl.drop_last(), 0),
{
    let ir = c0.ir;
    let es = ges(ir);
    let f = gcode(es, es.len() as int);
    let t = Task::GroupExit;
    assert(top.tasks@.last() == t);
    assert(top.tasks@.drop_last() =~= mid.tasks@);
    lemma_ngx_push(mid.tasks@, t);
    let j = i + 1;
    lemma_gcover_bounds(ir, es, f, top.exits@, mid.tasks@, fl.drop_last(), j, top.exits@.len() as int, false);
    assert(esize(es, i) == h);
    assert(glits(es, j) =~= glits(es, i));
    assert(gcls(es, j) =~= gcls(es, i));
    assert(gnr(es, j) == gnr(es, i));
    assert forall|q: int| 0 <= q < cpos(es, i) + h implies (#[trigger] c.prog.insts@[q] == top.prog.insts@[q] && (pend(
        top.tasks@,
        top.exits@,
        q,
    ) ==> pend(c.tasks@, c.exits@, q))) || c.prog.insts@[q] == f[q] by {
        lemma_psplit_push(mid.tasks@, t, q);
    }
    lemma_agree(top.prog.insts@, c.prog.insts@, f, cpos(es, i) + h, cpos(es, j), top.tasks@, top.exits@, c.tasks@, c.exits@);
    lemma_gcover_top(ir, es, f, c.exits@, c.tasks@, fl.drop_last(), j, c.exits@.len() as int);
    j
}

/// An `AltEnd` task meets no error but for want of memory: its exits
/// are `Jump`s, and there is room.
#[verifier::spinoff_prover]
pub(crate) proof fn lemma_g_pre_end<U: CodeUnit>(
    c0: Compiler<'_, U>,
    top: Compiler<'_, U>,
    mid: Compiler<'_, U>,
    base: usize,
    then: bool,
    i: int,
    fl: Seq<(bool, int, int)>,
)
    requires
        grun_start(c0),
        gstate(c0, top, i, fl, 0),
        popped(top, mid, Task::AltEnd { base, then }),
    ensures
        !then && super::end_ready(mid, base),
{
    let ir = c0.ir;
    let es = ges(ir);
    let f = gcode(es, es.len() as int);
    let t = Task::AltEnd { base, then };
    assert(top.tasks@.last() == t);
    assert(top.tasks@.drop_last() =~= mid.tasks@);
    lemma_gcover_bounds(ir, es, f, top.exits@, top.tasks@, fl, i, top.exits@.len() as int, true);
    lemma_gcode_len(es, i);
    assert forall|q: int| base <= q < mid.exits@.len() implies (#[trigger] mid.exits@[q]) < mid.prog.insts@.len()
        && mid.prog.insts@[mid.exits@[q] as int] is Jump by {
        let k = mid.exits@[q] as int;
        assert(f[k] == Inst::Jump(cpos(es, i) as u32));
        assert(top.prog.insts@[k] == f[k] || (top.prog.insts@[k] == zt(f[k]) && pend(top.tasks@, top.exits@, k)));
    }
}

/// An `AltEnd` task moves [`gstate`] on at its alternation's `)`: the
/// alternation's exits, each a `Jump` here, patched and done
/// ([`super::alt_ended`]).
#[verifier::spinoff_prover]
pub(crate) proof fn lemma_g_altend<U: CodeUnit>(
    c0: Compiler<'_, U>,
    top: Compiler<'_, U>,
    mid: Compiler<'_, U>,
    c: Compiler<'_, U>,
    base: usize,
    i: int,
    fl: Seq<(bool, int, int)>,
)
    requires
        grun_start(c0),
        gstate(c0, top, i, fl, 0),
        popped(top, mid, Task::AltEnd { base, then: false }),
        super::alt_ended(mid, c, base),
        c.ir == mid.ir,
        c.guard == mid.guard,
    ensures
        gstate(c0, c, i, fl.drop_last(), 0),
{
    let ir = c0.ir;
    let es = ges(ir);
    let f = gcode(es, es.len() as int);
    let t = Task::AltEnd { base, then: false };
    assert(top.tasks@.last() == t);
    assert(top.tasks@.drop_last() =~= mid.tasks@);
    let ex = top.exits@;
    let done = ex.subrange(base as int, ex.len() as int);
    let kept = ex.subrange(0, base as int);
    assert(exits_to(f, ex, base as int, ex.len() as int, cpos(es, i), cpos(es, i)));
    lemma_gcover_bounds(ir, es, f, ex, top.tasks@, fl, i, ex.len() as int, true);
    assert(c.exits@ == kept);
    assert forall|q: int| 0 <= q < cpos(es, i) implies (#[trigger] c.prog.insts@[q] == top.prog.insts@[q] && (pend(
        top.tasks@,
        top.exits@,
        q,
    ) ==> pend(c.tasks@, c.exits@, q))) || c.prog.insts@[q] == f[q] by {
        lemma_psplit_push(mid.tasks@, t, q);
        if done.contains(q as u32) {
            lemma_gcode_len(es, i);
            assert(es.len() < 0xaaa3);
            assert((q as u32) as int == q);
            let w = choose|w: int| 0 <= w < done.len() && done[w] == q as u32;
            assert(ex[base + w] == q as u32);
            assert(f[ex[base + w] as int] == Inst::Jump(cpos(es, i) as u32));
            assert(f[q] == Inst::Jump(cpos(es, i) as u32));
        } else if ex.contains(q as u32) {
            let w = choose|w: int| 0 <= w < ex.len() && ex[w] == q as u32;
            if w >= base {
                assert(done[w - base] == q as u32);
            } else {
                assert(kept[w] == q as u32);
            }
        }
    }
    lemma_agree(top.prog.insts@, c.prog.insts@, f, cpos(es, i), cpos(es, i), top.tasks@, top.exits@, c.tasks@, c.exits@);
    lemma_gcover_ex(ir, es, f, ex, kept, mid.tasks@, fl.drop_last(), i, base as int, false);
    lemma_ngx_push(mid.tasks@, t);
    lemma_gcover_top(ir, es, f, c.exits@, c.tasks@, fl.drop_last(), i, c.exits@.len() as int);
}

/// A piece's elements, where they are in `es`, open and end with a
/// literal character just when it is one.
pub(crate) proof fn lemma_piece_ends(nodes: Seq<ir::Node>, es: Seq<GTok>, x: int, lo: int, q: int)
    requires
        cigw(nodes, x, lo, 0),
        at(es, q, cigt(nodes, x, 0)),
    ensures
        cigt(nodes, x, 0).len() >= 1,
        pchar(es, q) == cg_pcre2_syntax::subset::cased_lit(&nodes[x]),
        pchar(es, q + cigt(nodes, x, 0).len() - 1) == cg_pcre2_syntax::subset::cased_lit(&nodes[x]),
{
    let g = cigt(nodes, x, 0);
    lemma_igw_class(nodes, x, lo, 0);
    if !(nodes[x].kind is Repeat) && !(nodes[x].kind is Group) && !(nodes[x].kind is Capture) && !(nodes[x].kind is Assertion) {
        cg_pcre2_syntax::subset::lemma_gitem_item(&nodes[x]);
    }
    if cg_pcre2_syntax::subset::igopt_at(nodes, x) {
        assert(cigw(nodes, x - 1, lo, 0));
        let b = cigt(nodes, x - 2, 2);
        let o = GTok::Open(nodes[x - 1].kind is Capture);
        assert(g == seq![o] + b + seq![GTok::Close(true)]);
        lemma_at_split(es, q, seq![o] + b, seq![GTok::Close(true)]);
        lemma_at_split(es, q, seq![o], b);
        lemma_at_one(es, q, o);
        lemma_at_one(es, q + 1 + b.len(), GTok::Close(true));
    } else if nodes[x].kind is Group || nodes[x].kind is Capture {
        let o = GTok::Open(nodes[x].kind is Capture);
        let b = cigt(nodes, x - 1, 2);
        assert(g == seq![o] + b + seq![GTok::Close(false)]);
        lemma_at_split(es, q, seq![o] + b, seq![GTok::Close(false)]);
        lemma_at_split(es, q, seq![o], b);
        lemma_at_one(es, q, o);
        lemma_at_one(es, q + 1 + b.len(), GTok::Close(false));
    } else {
        lemma_at_one(es, q, g[0]);
    }
}

/// A `Node` task of a group moves [`gstate`] on into its body: its `(`
/// first, if it is a group's body, then the body's task, after its own
/// `(`, and the group's exit ([`super::gentered`]).
#[verifier::spinoff_prover]
pub(crate) proof fn lemma_g_group<U: CodeUnit>(
    c0: Compiler<'_, U>,
    top: Compiler<'_, U>,
    mid: Compiler<'_, U>,
    c: Compiler<'_, U>,
    id: NodeId,
    i: int,
    fl: Seq<(bool, int, int)>,
) -> (r: (int, Seq<(bool, int, int)>))
    requires
        grun_start(c0),
        gstate(c0, top, i, fl, 0),
        popped(top, mid, Task::Node(id)),
        c0.ir.nodes@[id.spec_index() as int].kind is Group,
        !gopt_task(mid.tasks@),
        super::gentered(mid, c, id),
        c.ir == mid.ir,
    ensures
        gstate(c0, c, r.0, r.1, 0),
{
    let ir = c0.ir;
    let n = ir.nodes@;
    let es = ges(ir);
    let f = gcode(es, es.len() as int);
    let ex = top.exits@;
    let eb = ex.len() as int;
    let k = id.spec_index() as int;
    let op = fl.last().0;
    let lo = fl.last().1;
    let cls = fl.last().2;
    let o: int = if op { 1 } else { 0 };
    let tk = Task::Node(id);
    assert(top.tasks@.last() == tk);
    assert(top.tasks@.drop_last() =~= mid.tasks@);
    let rfl = fl.drop_last();
    lemma_igw_class(n, k, lo, cls);
    let ch = n[k].kind->Group_0;
    let b = cigt(n, k - 1, 2);
    let g = cigt(n, k, cls);
    assert(g == seq![GTok::Open(false)] + b + seq![GTok::Close(false)]);
    let p = i + o;
    if op {
        lemma_cskip_tree(n, es, k, cls, p);
        lemma_open_plain(es, i, g);
    }
    lemma_at_split(es, p, seq![GTok::Open(false)] + b, seq![GTok::Close(false)]);
    lemma_at_split(es, p, seq![GTok::Open(false)], b);
    lemma_at_one(es, p, GTok::Open(false));
    let e1 = p + 1 + b.len();
    lemma_at_one(es, e1, GTok::Close(false));
    // The group's `)` closes its `(`, which does not capture; the
    // capturing groups are its body's.
    lemma_cskip_tree(n, es, k - 1, 2, p + 1);
    assert(gcl(es, p + 1, 0) == gcl(es, e1, 0));
    assert(!gopt(es, p));
    lemma_gop_close(es, p);
    assert(!gcap(es, e1));
    assert(gnr(es, p + 1) == gnr(es, p));
    assert(gnr(es, e1 + 1) == gnr(es, e1));
    assert(gnr(es, p) == gnr(es, i));
    assert(igcaps(n, k, cls) == igcaps(n, k - 1, 2));
    assert(caps_at(es, igcaps(n, k - 1, 2), p + 1, e1));
    let fl1 = rfl.push((false, 0int, 0int));
    let fl2 = fl1.push((true, lo, 2int));
    let s1 = mid.tasks@.push(Task::GroupExit);
    assert(c.tasks@ == s1.push(Task::Node(ch)));
    assert(s1.drop_last() =~= mid.tasks@);
    assert(fl1.drop_last() =~= rfl);
    assert(gcover(ir, es, f, ex, s1, fl1, e1, eb, false));
    assert(c.tasks@.drop_last() =~= s1);
    assert(fl2.drop_last() =~= fl1);
    assert(ch.spec_index() == k - 1);
    assert(gcover(ir, es, f, ex, c.tasks@, fl2, p, eb, true));
    assert forall|q: int| 0 <= q < cpos(es, i) implies (#[trigger] c.prog.insts@[q] == top.prog.insts@[q] && (pend(
        top.tasks@,
        top.exits@,
        q,
    ) ==> pend(c.tasks@, c.exits@, q))) || c.prog.insts@[q] == f[q] by {
        lemma_psplit_push(mid.tasks@, tk, q);
        lemma_psplit_push(mid.tasks@, Task::GroupExit, q);
        lemma_psplit_push(s1, Task::Node(ch), q);
    }
    lemma_agree(top.prog.insts@, c.prog.insts@, f, cpos(es, i), cpos(es, p), top.tasks@, top.exits@, c.tasks@, c.exits@);
    lemma_ngx_push(mid.tasks@, tk);
    lemma_ngx_push(mid.tasks@, Task::GroupExit);
    lemma_ngx_push(s1, Task::Node(ch));
    (p, fl2)
}

/// The frames of the tasks [`seg_stack`] pushes for the pieces `items`
/// from `s` on, whose nodes start at `lo`: each piece's, from where the
/// items before it end.
pub(crate) open spec fn segfl(items: Seq<NodeId>, ks: Seq<Tok>, lo: int, s: int) -> Seq<(bool, int, int)>
    decreases ks.len() - s,
{
    if 0 <= s < ks.len() {
        segfl(items, ks, lo, subset::seg_next(ks, s)).push((false, igmid(items.subrange(0, s), lo), 0int))
    } else {
        Seq::empty()
    }
}

/// [`ccrest`] from `s` on sits where the items before `s` end.
pub(crate) proof fn lemma_crest_at(nodes: Seq<ir::Node>, es: Seq<GTok>, items: Seq<NodeId>, hi: int, p: int, s: int)
    requires
        at(es, p, ccrest(nodes, items, 0, hi)),
        0 <= s <= items.len(),
    ensures
        at(es, p + ccrest(nodes, items, 0, hi).len() - ccrest(nodes, items, s, hi).len(), ccrest(nodes, items, s, hi)),
        ccrest(nodes, items, s, hi).len() <= ccrest(nodes, items, 0, hi).len(),
    decreases s,
{
    if s > 0 {
        lemma_crest_at(nodes, es, items, hi, p, s - 1);
        let g: Seq<GTok> = if items[s - 1].spec_index() < hi { cigt(nodes, items[s - 1].spec_index() as int, 0) } else { Seq::empty() };
        assert(ccrest(nodes, items, s - 1, hi) == g + ccrest(nodes, items, s, hi));
        lemma_at_split(es, p + ccrest(nodes, items, 0, hi).len() - ccrest(nodes, items, s - 1, hi).len(), g, ccrest(nodes, items, s, hi));
    }
}

/// A run of literal pieces from `s` to `e`: their elements are their
/// characters ([`lit_els`]), then the rest's.
pub(crate) proof fn lemma_crest_run(nodes: Seq<ir::Node>, items: Seq<NodeId>, ks: Seq<Tok>, hi: int, s: int, e: int)
    requires
        0 <= s <= e <= items.len(),
        ks.len() == items.len(),
        forall|k: int| s <= k < e ==> (#[trigger] items[k]).spec_index() < hi && cigt(nodes, items[k].spec_index() as int, 0)
            == seq![GTok::P(ks[k])] && ks[k] is Char,
    ensures
        ccrest(nodes, items, s, hi) == lit_els(subset::kind_chars(ks, s, e)) + ccrest(nodes, items, e, hi),
    decreases e - s,
{
    if s < e {
        lemma_crest_run(nodes, items, ks, hi, s + 1, e);
        assert(items[s].spec_index() < hi);
        assert(ks[s] is Char);
        assert(GTok::P(Tok::Char(tok_char(ks[s]))) == GTok::P(ks[s]));
        assert(lit_els(subset::kind_chars(ks, s, e)) =~= seq![GTok::P(ks[s])] + lit_els(subset::kind_chars(ks, s + 1, e)));
    } else {
        assert(lit_els(subset::kind_chars(ks, s, e)) =~= Seq::<GTok>::empty());
    }
}

/// The token of a piece of a `Concat` is a literal character just when
/// its node is a `Literal` written with case.
pub(crate) proof fn lemma_ks_lit(ir: &Ir, items: Seq<NodeId>, k: int)
    requires
        0 <= k < items.len(),
        items[k].spec_index() < ir.nodes@.len(),
    ensures
        subset::lit_at(ntoks(ir, items), k) == cg_pcre2_syntax::subset::cased_lit(&ir.nodes@[items[k].spec_index() as int]),
        ntoks(ir, items)[k] == cg_pcre2_syntax::subset::node_tok(ir, items[k].spec_index() as int),
{
}

/// Where piece `t` of the pieces `items` of a `Concat` (node `hi`) sits,
/// their elements from `p` on.
pub(crate) open spec fn ppos(nodes: Seq<ir::Node>, items: Seq<NodeId>, hi: int, p: int, t: int) -> int {
    p + ccrest(nodes, items, 0, hi).len() - ccrest(nodes, items, t, hi).len()
}

/// The pieces of a `Concat` the segment lemmas read: its items, a chain
/// of pieces from `lo`, their elements at `p` with no literal character
/// just before or after them, their capturing groups numbered by their
/// `(`s ([`caps_at`]).
pub(crate) open spec fn seg_ctx(ir: &Ir, es: Seq<GTok>, cid: NodeId, items: Seq<NodeId>, lo: int, p: int) -> bool {
    &&& ir.wf()
    &&& cid.spec_index() < ir.nodes@.len()
    &&& ir.nodes@[cid.spec_index() as int].kind matches ir::NodeKind::Concat(v) && v@ == items
    &&& cigws(ir.nodes@, items, lo, cid.spec_index() as int, 0)
    &&& at(es, p, ccrest(ir.nodes@, items, 0, cid.spec_index() as int))
    &&& !pchar(es, p - 1)
    &&& !pchar(es, ppos(ir.nodes@, items, cid.spec_index() as int, p, items.len() as int))
    &&& caps_at(
        es,
        cg_pcre2_syntax::subset::fcaps(ir.nodes@, items, 0, cid.spec_index() as int, 0),
        p,
        ppos(ir.nodes@, items, cid.spec_index() as int, p, items.len() as int),
    )
}

/// Piece `t` of a [`seg_ctx`], at [`ppos`]: a piece of the chain, its
/// elements there, opening and ending with a literal character just when
/// it is one.
pub(crate) proof fn lemma_seg_piece(ir: &Ir, es: Seq<GTok>, cid: NodeId, items: Seq<NodeId>, lo: int, p: int, t: int)
    requires
        seg_ctx(ir, es, cid, items, lo, p),
        0 <= t < items.len(),
    ensures
        items[t].spec_index() < cid.spec_index(),
        cigw(ir.nodes@, items[t].spec_index() as int, igmid(items.subrange(0, t), lo), 0),
        at(es, ppos(ir.nodes@, items, cid.spec_index() as int, p, t), cigt(ir.nodes@, items[t].spec_index() as int, 0)),
        ppos(ir.nodes@, items, cid.spec_index() as int, p, t + 1) == ppos(ir.nodes@, items, cid.spec_index() as int, p, t) + cigt(
            ir.nodes@,
            items[t].spec_index() as int,
            0,
        ).len(),
        pchar(es, ppos(ir.nodes@, items, cid.spec_index() as int, p, t)) == subset::lit_at(ntoks(ir, items), t),
        pchar(es, ppos(ir.nodes@, items, cid.spec_index() as int, p, t + 1) - 1) == subset::lit_at(ntoks(ir, items), t),
        !(ir.nodes@[items[t].spec_index() as int].kind is Concat) && !(ir.nodes@[items[t].spec_index() as int].kind is Alternation),
{
    let n = ir.nodes@;
    let hi = cid.spec_index() as int;
    cg_pcre2_syntax::subset::lemma_cigws_each(n, items, lo, hi, 0);
    lemma_crest_at(n, es, items, hi, p, t);
    let x = items[t].spec_index() as int;
    let gx = cigt(n, x, 0);
    assert(ccrest(n, items, t, hi) == gx + ccrest(n, items, t + 1, hi));
    lemma_at_split(es, ppos(n, items, hi, p, t), gx, ccrest(n, items, t + 1, hi));
    lemma_piece_ends(n, es, x, igmid(items.subrange(0, t), lo), ppos(n, items, hi, p, t));
    lemma_ks_lit(ir, items, t);
    lemma_igw_class(n, x, igmid(items.subrange(0, t), lo), 0);
}

/// Piece `t` of a [`seg_ctx`] and the pieces after it, numbered from
/// piece `t` on by their `(`s ([`caps_at`]): each so numbered.
pub(crate) proof fn lemma_seg_split(ir: &Ir, es: Seq<GTok>, cid: NodeId, items: Seq<NodeId>, lo: int, p: int, t: int)
    requires
        seg_ctx(ir, es, cid, items, lo, p),
        0 <= t < items.len(),
        caps_at(
            es,
            fcaps(ir.nodes@, items, t, cid.spec_index() as int, 0),
            ppos(ir.nodes@, items, cid.spec_index() as int, p, t),
            ppos(ir.nodes@, items, cid.spec_index() as int, p, items.len() as int),
        ),
    ensures
        caps_at(
            es,
            igcaps(ir.nodes@, items[t].spec_index() as int, 0),
            ppos(ir.nodes@, items, cid.spec_index() as int, p, t),
            ppos(ir.nodes@, items, cid.spec_index() as int, p, t + 1),
        ),
        caps_at(
            es,
            fcaps(ir.nodes@, items, t + 1, cid.spec_index() as int, 0),
            ppos(ir.nodes@, items, cid.spec_index() as int, p, t + 1),
            ppos(ir.nodes@, items, cid.spec_index() as int, p, items.len() as int),
        ),
{
    let n = ir.nodes@;
    let hi = cid.spec_index() as int;
    let end = ppos(n, items, hi, p, items.len() as int);
    lemma_seg_piece(ir, es, cid, items, lo, p, t);
    let x = items[t].spec_index() as int;
    let a = ppos(n, items, hi, p, t);
    let b = ppos(n, items, hi, p, t + 1);
    lemma_crest_at(n, es, items, hi, p, t + 1);
    assert(fcaps(n, items, t, hi, 0) == igcaps(n, x, 0) + fcaps(n, items, t + 1, hi, 0));
    cg_pcre2_syntax::subset::lemma_igcaps_len(n, x, igmid(items.subrange(0, t), lo), 0);
    lemma_gnr_at(es, a, cigt(n, x, 0));
    lemma_caps_split(es, igcaps(n, x, 0), fcaps(n, items, t + 1, hi, 0), a, b, end);
}

/// The capturing groups of the pieces of a [`seg_ctx`] from `t` on are
/// numbered by their `(`s ([`caps_at`]), and so are piece `t`'s.
pub(crate) proof fn lemma_seg_caps(ir: &Ir, es: Seq<GTok>, cid: NodeId, items: Seq<NodeId>, lo: int, p: int, t: int)
    requires
        seg_ctx(ir, es, cid, items, lo, p),
        0 <= t <= items.len(),
    ensures
        caps_at(
            es,
            fcaps(ir.nodes@, items, t, cid.spec_index() as int, 0),
            ppos(ir.nodes@, items, cid.spec_index() as int, p, t),
            ppos(ir.nodes@, items, cid.spec_index() as int, p, items.len() as int),
        ),
        t < items.len() ==> caps_at(
            es,
            igcaps(ir.nodes@, items[t].spec_index() as int, 0),
            ppos(ir.nodes@, items, cid.spec_index() as int, p, t),
            ppos(ir.nodes@, items, cid.spec_index() as int, p, t + 1),
        ),
    decreases t,
{
    if t > 0 {
        lemma_seg_caps(ir, es, cid, items, lo, p, t - 1);
        lemma_seg_split(ir, es, cid, items, lo, p, t - 1);
    }
    if t < items.len() {
        lemma_seg_split(ir, es, cid, items, lo, p, t);
    }
}

/// The element just before piece `s`, the `Concat`'s outside or the
/// piece before, is no literal character, if that piece is none.
pub(crate) proof fn lemma_seg_before(ir: &Ir, es: Seq<GTok>, cid: NodeId, items: Seq<NodeId>, lo: int, p: int, s: int)
    requires
        seg_ctx(ir, es, cid, items, lo, p),
        0 <= s <= items.len(),
        s == 0 || !subset::lit_at(ntoks(ir, items), s - 1),
    ensures
        !pchar(es, ppos(ir.nodes@, items, cid.spec_index() as int, p, s) - 1),
{
    if s > 0 {
        lemma_seg_piece(ir, es, cid, items, lo, p, s - 1);
    } else {
        lemma_crest_at(ir.nodes@, es, items, cid.spec_index() as int, p, 0);
    }
}

/// The element at piece `s`, the `Concat`'s outside after its pieces or
/// that piece, is no literal character, if that piece is none.
pub(crate) proof fn lemma_seg_after(ir: &Ir, es: Seq<GTok>, cid: NodeId, items: Seq<NodeId>, lo: int, p: int, s: int)
    requires
        seg_ctx(ir, es, cid, items, lo, p),
        0 <= s <= items.len(),
        s == items.len() || !subset::lit_at(ntoks(ir, items), s),
    ensures
        !pchar(es, ppos(ir.nodes@, items, cid.spec_index() as int, p, s)),
{
    if s < items.len() {
        lemma_seg_piece(ir, es, cid, items, lo, p, s);
    }
}

/// The `Node` task of piece `s` of a [`seg_ctx`], no run of literal
/// characters, covers it on what covers the rest.
#[verifier::spinoff_prover]
pub(crate) proof fn lemma_seg_node(
    ir: &Ir,
    es: Seq<GTok>,
    f: Seq<Inst>,
    ex: Seq<u32>,
    below: Seq<Task>,
    bfl: Seq<(bool, int, int)>,
    cid: NodeId,
    items: Seq<NodeId>,
    lo: int,
    p: int,
    eb: int,
    s: int,
)
    requires
        seg_ctx(ir, es, cid, items, lo, p),
        0 <= s < items.len(),
        seg_start(ntoks(ir, items), s),
        !subset::long_at(ntoks(ir, items), s),
        !gopt_task(below),
        gcover(ir, es, f, ex, below, bfl, ppos(ir.nodes@, items, cid.spec_index() as int, p, s + 1), eb, false),
    ensures
        gcover(
            ir,
            es,
            f,
            ex,
            below.push(Task::Node(items[s])),
            bfl.push((false, igmid(items.subrange(0, s), lo), 0int)),
            ppos(ir.nodes@, items, cid.spec_index() as int, p, s),
            eb,
            false,
        ),
{
    let ks = ntoks(ir, items);
    subset::lemma_seg_next(ks, s);
    lemma_seg_piece(ir, es, cid, items, lo, p, s);
    lemma_seg_caps(ir, es, cid, items, lo, p, s);
    if subset::lit_at(ks, s) {
        lemma_seg_before(ir, es, cid, items, lo, p, s);
        lemma_seg_after(ir, es, cid, items, lo, p, s + 1);
    }
    assert(below.push(Task::Node(items[s])).drop_last() =~= below);
    assert(bfl.push((false, igmid(items.subrange(0, s), lo), 0int)).drop_last() =~= bfl);
}

/// The pieces of a run of literal characters from piece `s` of a
/// [`seg_ctx`], to `nx`: each an ASCII literal character, its element
/// its token; a `LiteralRun` task's, of those characters.
#[verifier::spinoff_prover]
pub(crate) proof fn lemma_seg_run_facts(ir: &Ir, cid: NodeId, items: Seq<NodeId>, lo: int, s: int, nx: int)
    requires
        cid.spec_index() < ir.nodes@.len(),
        ir.nodes@[cid.spec_index() as int].kind matches ir::NodeKind::Concat(v) && v@ == items,
        cigws(ir.nodes@, items, lo, cid.spec_index() as int, 0),
        0 <= s < nx <= items.len(),
        forall|k: int| s <= k < nx ==> subset::lit_at(ntoks(ir, items), k),
    ensures
        forall|k: int| s <= k < nx ==> (#[trigger] items[k]).spec_index() < cid.spec_index() && cigt(ir.nodes@, items[k].spec_index() as int, 0)
            == seq![GTok::P(ntoks(ir, items)[k])] && ntoks(ir, items)[k] is Char,
        subset::lit_task(ir, cid, s as usize, nx as usize),
        subset::task_chars(ir, cid, s as usize, nx as usize) == subset::kind_chars(ntoks(ir, items), s, nx),
{
    let n = ir.nodes@;
    let hi = cid.spec_index() as int;
    let ks = ntoks(ir, items);
    if let ir::NodeKind::Concat(v) = &n[hi].kind {
        assert(v@.len() == v.len());
    }
    assert((s as usize) as int == s && (nx as usize) as int == nx);
    cg_pcre2_syntax::subset::lemma_cigws_each(n, items, lo, hi, 0);
    assert forall|k: int| s <= k < nx implies (#[trigger] items[k]).spec_index() < hi && cigt(n, items[k].spec_index() as int, 0)
        == seq![GTok::P(ks[k])] && ks[k] is Char && cg_pcre2_syntax::subset::ir_ascii(&n[items[k].spec_index() as int].kind) by {
        assert(subset::lit_at(ks, k));
        lemma_ks_lit(ir, items, k);
        lemma_piece_elem_lit(ir, items[k].spec_index() as int, igmid(items.subrange(0, k), lo));
    }
    assert(Seq::new(items.len(), |j: int| cg_pcre2_syntax::subset::node_tok(ir, items[j].spec_index() as int)) =~= ks);
}

/// The `LiteralRun` task of the run of literal characters from piece
/// `s` of a [`seg_ctx`] covers it on what covers the rest.
#[verifier::spinoff_prover]
pub(crate) proof fn lemma_seg_run(
    ir: &Ir,
    es: Seq<GTok>,
    f: Seq<Inst>,
    ex: Seq<u32>,
    below: Seq<Task>,
    bfl: Seq<(bool, int, int)>,
    cid: NodeId,
    items: Seq<NodeId>,
    lo: int,
    p: int,
    eb: int,
    s: int,
)
    requires
        seg_ctx(ir, es, cid, items, lo, p),
        0 <= s < items.len(),
        seg_start(ntoks(ir, items), s),
        subset::long_at(ntoks(ir, items), s),
        gcover(ir, es, f, ex, below, bfl, ppos(ir.nodes@, items, cid.spec_index() as int, p, subset::seg_next(ntoks(ir, items), s)), eb, false),
    ensures
        gcover(
            ir,
            es,
            f,
            ex,
            below.push(Task::LiteralRun { node: cid, start: s as usize, end: subset::seg_next(ntoks(ir, items), s) as usize }),
            bfl.push((false, igmid(items.subrange(0, s), lo), 0int)),
            ppos(ir.nodes@, items, cid.spec_index() as int, p, s),
            eb,
            false,
        ),
{
    let n = ir.nodes@;
    let hi = cid.spec_index() as int;
    let ks = ntoks(ir, items);
    let nx = subset::seg_next(ks, s);
    subset::lemma_seg_next(ks, s);
    lemma_seg_run_facts(ir, cid, items, lo, s, nx);
    lemma_crest_run(n, items, ks, hi, s, nx);
    lemma_crest_at(n, es, items, hi, p, s);
    let cs = subset::kind_chars(ks, s, nx);
    lemma_at_split(es, ppos(n, items, hi, p, s), lit_els(cs), ccrest(n, items, nx, hi));
    assert(lit_els(cs).len() == nx - s);
    lemma_seg_before(ir, es, cid, items, lo, p, s);
    lemma_seg_after(ir, es, cid, items, lo, p, nx);
    let t = Task::LiteralRun { node: cid, start: s as usize, end: nx as usize };
    assert(below.push(t).drop_last() =~= below);
    assert(bfl.push((false, igmid(items.subrange(0, s), lo), 0int)).drop_last() =~= bfl);
}

/// The tasks [`Compiler::concat`] pushes for the pieces `items` of a
/// `Concat` from `s` on, on `bs`, cover the pieces' elements and then
/// what `bs` covers.
pub(crate) proof fn lemma_g_segs(
    ir: &Ir,
    es: Seq<GTok>,
    f: Seq<Inst>,
    ex: Seq<u32>,
    bs: Seq<Task>,
    bfl: Seq<(bool, int, int)>,
    cid: NodeId,
    items: Seq<NodeId>,
    lo: int,
    p: int,
    eb: int,
    s: int,
)
    requires
        seg_ctx(ir, es, cid, items, lo, p),
        gcover(ir, es, f, ex, bs, bfl, ppos(ir.nodes@, items, cid.spec_index() as int, p, items.len() as int), eb, false),
        0 <= s <= items.len(),
        seg_start(ntoks(ir, items), s),
        !gopt_task(bs),
    ensures
        gcover(
            ir,
            es,
            f,
            ex,
            bs + seg_stack(cid, items, ntoks(ir, items), s),
            bfl + segfl(items, ntoks(ir, items), lo, s),
            ppos(ir.nodes@, items, cid.spec_index() as int, p, s),
            eb,
            false,
        ),
    decreases items.len() - s,
{
    let ks = ntoks(ir, items);
    if s == items.len() {
        assert(bs + seg_stack(cid, items, ks, s) =~= bs);
        assert(bfl + segfl(items, ks, lo, s) =~= bfl);
    } else {
        let nx = subset::seg_next(ks, s);
        subset::lemma_seg_next(ks, s);
        lemma_g_segs(ir, es, f, ex, bs, bfl, cid, items, lo, p, eb, nx);
        let t = seg_task(cid, items, ks, s);
        let fr = (false, igmid(items.subrange(0, s), lo), 0int);
        let below = bs + seg_stack(cid, items, ks, nx);
        let bfl2 = bfl + segfl(items, ks, lo, nx);
        assert(bs + seg_stack(cid, items, ks, s) =~= below.push(t));
        assert(bfl + segfl(items, ks, lo, s) =~= bfl2.push(fr));
        // The task below the piece's is the next piece's, or what is
        // below the `Concat`'s.
        if nx < ks.len() {
            let st = seg_stack(cid, items, ks, nx);
            assert(st == seg_stack(cid, items, ks, subset::seg_next(ks, nx)).push(seg_task(cid, items, ks, nx)));
            assert(below.last() == st.last());
        } else {
            assert(below =~= bs);
        }
        if subset::long_at(ks, s) {
            lemma_seg_run(ir, es, f, ex, below, bfl2, cid, items, lo, p, eb, s);
        } else {
            lemma_seg_node(ir, es, f, ex, below, bfl2, cid, items, lo, p, eb, s);
        }
    }
}

/// A literal piece's node is an ASCII literal character, its element its
/// token.
pub(crate) proof fn lemma_piece_elem_lit(ir: &Ir, k: int, lo: int)
    requires
        cigw(ir.nodes@, k, lo, 0),
        cg_pcre2_syntax::subset::cased_lit(&ir.nodes@[k]),
    ensures
        cg_pcre2_syntax::subset::ir_ascii(&ir.nodes@[k].kind),
        cigt(ir.nodes@, k, 0) == seq![GTok::P(cg_pcre2_syntax::subset::node_tok(ir, k))],
        cg_pcre2_syntax::subset::node_tok(ir, k) is Char,
{
    cg_pcre2_syntax::subset::lemma_ntok(ir.nodes@[k]);
}

/// Tasks pushed keep every `Split` the others wait to patch.
pub(crate) proof fn lemma_psplit_append(s: Seq<Task>, t: Seq<Task>, k: int)
    requires
        psplit(s, k),
    ensures
        psplit(s + t, k),
    decreases t.len(),
{
    if t.len() > 0 {
        lemma_psplit_append(s, t.drop_last(), k);
        assert(s + t =~= (s + t.drop_last()).push(t.last()));
        lemma_psplit_push(s + t.drop_last(), t.last(), k);
    } else {
        assert(s + t =~= s);
    }
}

/// Tasks pushed that are no `GroupExit` open no group.
pub(crate) proof fn lemma_ngx_append(s: Seq<Task>, t: Seq<Task>)
    requires
        forall|q: int| 0 <= q < t.len() ==> !(#[trigger] t[q] is GroupExit),
    ensures
        ngx(s + t) == ngx(s),
    decreases t.len(),
{
    if t.len() > 0 {
        assert forall|q: int| 0 <= q < t.drop_last().len() implies !(#[trigger] t.drop_last()[q] is GroupExit) by {
            assert(t.drop_last()[q] == t[q]);
        }
        lemma_ngx_append(s, t.drop_last());
        assert(s + t =~= (s + t.drop_last()).push(t.last()));
        assert(t.last() == t[t.len() - 1]);
        lemma_ngx_push(s + t.drop_last(), t.last());
    } else {
        assert(s + t =~= s);
    }
}

/// [`seg_stack`]'s tasks are `Node`s and `LiteralRun`s.
pub(crate) proof fn lemma_seg_kinds(node: NodeId, items: Seq<NodeId>, ks: Seq<Tok>, s: int)
    ensures
        forall|q: int| 0 <= q < seg_stack(node, items, ks, s).len() ==> !(#[trigger] seg_stack(node, items, ks, s)[q] is GroupExit),
    decreases ks.len() - s,
{
    if 0 <= s < ks.len() {
        let nx = subset::seg_next(ks, s);
        lemma_seg_kinds(node, items, ks, nx);
        let st = seg_stack(node, items, ks, s);
        assert forall|q: int| 0 <= q < st.len() implies !(#[trigger] st[q] is GroupExit) by {
            if q < seg_stack(node, items, ks, nx).len() {
                assert(st[q] == seg_stack(node, items, ks, nx)[q]);
            }
        }
    }
}

/// A `Node` task of a `Concat` moves [`gstate`] on to its pieces: its
/// `(` first, if it is a group's body, then the pieces' tasks
/// ([`super::gentered`], [`lemma_g_segs`]).
#[verifier::spinoff_prover]
pub(crate) proof fn lemma_g_concat<U: CodeUnit>(
    c0: Compiler<'_, U>,
    top: Compiler<'_, U>,
    mid: Compiler<'_, U>,
    c: Compiler<'_, U>,
    id: NodeId,
    i: int,
    fl: Seq<(bool, int, int)>,
) -> (r: (int, Seq<(bool, int, int)>))
    requires
        grun_start(c0),
        gstate(c0, top, i, fl, 0),
        popped(top, mid, Task::Node(id)),
        c0.ir.nodes@[id.spec_index() as int].kind is Concat,
        super::gentered(mid, c, id),
        c.ir == mid.ir,
    ensures
        gstate(c0, c, r.0, r.1, 0),
{
    let ir = c0.ir;
    let n = ir.nodes@;
    let es = ges(ir);
    let f = gcode(es, es.len() as int);
    let ex = top.exits@;
    let eb = ex.len() as int;
    let k = id.spec_index() as int;
    let op = fl.last().0;
    let lo = fl.last().1;
    let cls = fl.last().2;
    let o: int = if op { 1 } else { 0 };
    let tk = Task::Node(id);
    assert(top.tasks@.last() == tk);
    assert(top.tasks@.drop_last() =~= mid.tasks@);
    let rfl = fl.drop_last();
    lemma_igw_class(n, k, lo, cls);
    let items = n[k].kind->Concat_0@;
    assert(cigws(n, items, lo, k, 0));
    let g = cigt(n, k, cls);
    assert(g == cigts(n, items, k, 0));
    cg_pcre2_syntax::subset::lemma_ccrest(n, items, k);
    let p = i + o;
    if op {
        lemma_cskip_tree(n, es, k, cls, p);
        lemma_open_plain(es, i, g);
    }
    assert(ccrest(n, items, items.len() as int, k) =~= Seq::<GTok>::empty());
    assert(igcaps(n, k, cls) == cg_pcre2_syntax::subset::igcapss(n, items, k, 0));
    cg_pcre2_syntax::subset::lemma_fcaps(n, items, k, 0);
    assert(gnr(es, p) == gnr(es, i));
    assert(seg_ctx(ir, es, id, items, lo, p));
    let ks = ntoks(ir, items);
    lemma_g_segs(ir, es, f, ex, mid.tasks@, rfl, id, items, lo, p, eb, 0);
    let fl2 = rfl + segfl(items, ks, lo, 0);
    assert(c.tasks@ == mid.tasks@ + seg_stack(id, items, ks, 0));
    assert forall|q: int| 0 <= q < cpos(es, i) implies (#[trigger] c.prog.insts@[q] == top.prog.insts@[q] && (pend(
        top.tasks@,
        top.exits@,
        q,
    ) ==> pend(c.tasks@, c.exits@, q))) || c.prog.insts@[q] == f[q] by {
        lemma_psplit_push(mid.tasks@, tk, q);
        if psplit(mid.tasks@, q) {
            lemma_psplit_append(mid.tasks@, seg_stack(id, items, ks, 0), q);
        }
    }
    lemma_agree(top.prog.insts@, c.prog.insts@, f, cpos(es, i), cpos(es, p), top.tasks@, top.exits@, c.tasks@, c.exits@);
    lemma_ngx_push(mid.tasks@, tk);
    lemma_seg_kinds(id, items, ks, 0);
    lemma_ngx_append(mid.tasks@, seg_stack(id, items, ks, 0));
    lemma_gcover_top(ir, es, f, c.exits@, c.tasks@, fl2, p, c.exits@.len() as int);
    (p, fl2)
}

/// The alternatives of an alternation from `j` on, each after a `|`,
/// hide no `)` from [`gcl`].
pub(crate) proof fn lemma_cskip_arest(nodes: Seq<ir::Node>, es: Seq<GTok>, bs: Seq<NodeId>, j: int, a: int, q: int)
    requires
        a <= nodes.len(),
        0 <= j,
        at(es, q, carest(nodes, bs, j, a)),
    ensures
        cskip(es, q, carest(nodes, bs, j, a).len() as int),
    decreases bs.len() - j,
{
    if j < bs.len() {
        let g: Seq<GTok> = if bs[j].spec_index() < a { cigt(nodes, bs[j].spec_index() as int, 1) } else { Seq::empty() };
        let rest = carest(nodes, bs, j + 1, a);
        assert(carest(nodes, bs, j, a) == seq![GTok::Bar] + g + rest);
        lemma_at_split(es, q, seq![GTok::Bar] + g, rest);
        lemma_at_split(es, q, seq![GTok::Bar], g);
        lemma_at_one(es, q, GTok::Bar);
        lemma_skip_elem(es, q);
        if bs[j].spec_index() < a {
            lemma_cskip_tree(nodes, es, bs[j].spec_index() as int, 1, q + 1);
        } else {
            lemma_skip_none(es, q + 1);
        }
        lemma_cskip_arest(nodes, es, bs, j + 1, a, q + 1 + g.len());
        lemma_skip_join(es, q, 1, g.len() as int, 0);
        lemma_skip_join(es, q, (1 + g.len()) as int, rest.len() as int, 0);
    } else {
        lemma_skip_none(es, q);
    }
}

/// Alternative `x` of a body's alternatives `bs`, its nodes `lo` to
/// `hi`: an alternative below `hi`, its nodes from where the ones before
/// it end.
pub(crate) proof fn lemma_alt_nth(nodes: Seq<ir::Node>, bs: Seq<NodeId>, lo: int, hi: int, x: int)
    requires
        cg_pcre2_syntax::subset::cigws(nodes, bs, lo, hi, 1),
        0 <= x < bs.len(),
    ensures
        bs[x].spec_index() < hi,
        cigw(nodes, bs[x].spec_index() as int, igmid(bs.subrange(0, x), lo), 1),
        !(nodes[bs[x].spec_index() as int].kind is Alternation),
        0 <= igmid(bs.subrange(0, x), lo) <= bs[x].spec_index() < nodes.len(),
{
    cg_pcre2_syntax::subset::lemma_cigws_each(nodes, bs, lo, hi, 1);
    assert(bs[x].spec_index() < hi);
    lemma_igw_class(nodes, bs[x].spec_index() as int, igmid(bs.subrange(0, x), lo), 1);
}

/// The `(` or `|` at `q` before alternative `j` of an alternation, its
/// elements `g` then the rest's ([`carest`]) and the `)`: the next
/// separator is just past `g`, a `|` but after the last alternative;
/// and the `)` is the group's.
pub(crate) proof fn lemma_calt_sep(nodes: Seq<ir::Node>, es: Seq<GTok>, bs: Seq<NodeId>, j: int, a: int, q: int)
    requires
        0 <= j < bs.len(),
        bs[j].spec_index() < a <= nodes.len(),
        !(nodes[bs[j].spec_index() as int].kind is Alternation),
        es[q] is Open || es[q] is Bar,
        at(es, q + 1, cigt(nodes, bs[j].spec_index() as int, 1) + carest(nodes, bs, j + 1, a)),
        q + 1 + cigt(nodes, bs[j].spec_index() as int, 1).len() + carest(nodes, bs, j + 1, a).len() < es.len(),
        es[q + 1 + cigt(nodes, bs[j].spec_index() as int, 1).len() + carest(nodes, bs, j + 1, a).len()] is Close,
    ensures
        nxt(es, q) == q + 1 + cigt(nodes, bs[j].spec_index() as int, 1).len(),
        gclose(es, q) == q + 1 + cigt(nodes, bs[j].spec_index() as int, 1).len() + carest(nodes, bs, j + 1, a).len(),
        galt(es, q) == (j + 1 < bs.len()),
{
    let g = cigt(nodes, bs[j].spec_index() as int, 1);
    let rest = carest(nodes, bs, j + 1, a);
    let m = q + 1 + g.len();
    lemma_at_split(es, q + 1, g, rest);
    lemma_cskip_tree(nodes, es, bs[j].spec_index() as int, 1, q + 1);
    assert(tdepth(nodes, bs[j].spec_index() as int, 1) == 0);
    assert(gnext(es, q + 1, 0) == gnext(es, m, 0));
    assert(gcl(es, q + 1, 0) == gcl(es, m, 0));
    lemma_cskip_arest(nodes, es, bs, j + 1, a, m);
    assert(gcl(es, m, 0) == gcl(es, m + rest.len(), 0));
    if j + 1 < bs.len() {
        assert(rest[0] == GTok::Bar);
        assert(rest =~= seq![rest[0]] + rest.drop_first());
        lemma_at_split(es, m, seq![rest[0]], rest.drop_first());
        lemma_at_one(es, m, rest[0]);
    } else {
        assert(rest =~= Seq::<GTok>::empty());
    }
}

/// A `Node` task of an alternation moves [`gstate`] on past its group's
/// `(`: the first alternative's `Split`, still to patch, after the
/// `RegSavePos` of a capturing group's `(`, emitted already (`h`); and
/// the tasks of the first alternative and of the rest
/// ([`super::gentered`]).
#[verifier::spinoff_prover]
pub(crate) proof fn lemma_g_alt<U: CodeUnit>(
    c0: Compiler<'_, U>,
    top: Compiler<'_, U>,
    mid: Compiler<'_, U>,
    c: Compiler<'_, U>,
    id: NodeId,
    i: int,
    fl: Seq<(bool, int, int)>,
    h: int,
) -> (r: (int, Seq<(bool, int, int)>))
    requires
        grun_start(c0),
        gstate(c0, top, i, fl, h),
        popped(top, mid, Task::Node(id)),
        c0.ir.nodes@[id.spec_index() as int].kind is Alternation,
        super::gentered(mid, c, id),
        c.ir == mid.ir,
    ensures
        gstate(c0, c, r.0, r.1, 0),
{
    let ir = c0.ir;
    let n = ir.nodes@;
    let es = ges(ir);
    let f = gcode(es, es.len() as int);
    let ex = top.exits@;
    let eb = ex.len() as int;
    let k = id.spec_index() as int;
    let lo = fl.last().1;
    let cls = fl.last().2;
    let tk = Task::Node(id);
    assert(top.tasks@.last() == tk);
    assert(top.tasks@.drop_last() =~= mid.tasks@);
    let rfl = fl.drop_last();
    lemma_igw_class(n, k, lo, cls);
    let bs = n[k].kind->Alternation_0@;
    assert(bs == alts(ir, id));
    assert(cigws(n, bs, lo, k, 1));
    assert(bs.len() >= 2);
    lemma_alt_nth(n, bs, lo, k, 0);
    assert(bs.subrange(0, 0) =~= Seq::<NodeId>::empty());
    let g = cigt(n, k, 2);
    cg_pcre2_syntax::subset::lemma_carest(n, bs, k);
    let b0 = bs[0].spec_index() as int;
    let g0 = cigt(n, b0, 1);
    let r1 = carest(n, bs, 1, k);
    assert(g == g0 + r1);
    let e = i + 1 + g.len();
    lemma_calt_sep(n, es, bs, 0, k, i);
    let m0 = i + 1 + g0.len();
    lemma_at_split(es, i + 1, g0, r1);
    lemma_gcover_bounds(ir, es, f, ex, top.tasks@, fl, i, eb, true);
    assert(fl.last().0);
    // The `(`'s code: an optional group's `Split` past it, then a
    // capturing group's `RegSavePos` (`h` of them), then the first
    // alternative's `Split`.
    assert(es[i] is Open);
    assert(h == (if es[i] == GTok::Open(true) {
        1int
    } else {
        0int
    }) + if gopt(es, i) {
        1int
    } else {
        0int
    });
    let pc = cpos(es, i) + h;
    lemma_gcode_prefix(es, i, es.len() as int);
    lemma_gcode_prefix(es, i + 1, m0);
    lemma_gcode_len(es, es.len() as int);
    lemma_gcode_len(es, i);
    lemma_ecode_len(es, i);
    assert(galt(es, i));
    if h == 2 {
        assert(ecode(es, i)[2] == split_at(es, i, 3));
        assert(f[cpos(es, i) + 2] == ecode(es, i)[2]);
    } else if h == 1 {
        assert(ecode(es, i)[1] == split_at(es, i, 2));
        assert(f[cpos(es, i) + 1] == ecode(es, i)[1]);
    } else {
        assert(ecode(es, i) == seq![split_at(es, i, 1)]);
        assert(f[cpos(es, i) + 0] == ecode(es, i)[0]);
    }
    assert(es.len() < 0xaaa3);
    assert(cpos(es, i + 1) == pc + 1);
    assert(c.prog.insts@ == top.prog.insts@.push(Inst::Split { first: (pc + 1) as u32, second: 0 }));
    // Its capturing groups: the first alternative's, then the rest's.
    cg_pcre2_syntax::subset::lemma_fcaps(n, bs, k, 1);
    assert(fcaps(n, bs, 0, k, 1) == igcaps(n, b0, 1) + fcaps(n, bs, 1, k, 1));
    cg_pcre2_syntax::subset::lemma_igcaps_len(n, b0, lo, 1);
    lemma_gnr_at(es, i + 1, g0);
    lemma_caps_split(es, igcaps(n, b0, 1), fcaps(n, bs, 1, k, 1), i + 1, m0, e);
    assert(gnr(es, i + 1) == gnr(es, i) + hreg(es, i, h));
    let an = Task::AltNext { node: id, index: 0, split: pc as u32, base: ex.len() as usize };
    let s1 = mid.tasks@.push(an);
    assert(c.tasks@ == s1.push(Task::Node(bs[0])));
    let fl1 = rfl.push((false, lo, 2int));
    let fl2 = fl1.push((false, lo, 1int));
    assert(s1.drop_last() =~= mid.tasks@);
    assert(fl1.drop_last() =~= rfl);
    assert(c.tasks@.drop_last() =~= s1);
    assert(fl2.drop_last() =~= fl1);
    assert(at(es, m0, r1));
    assert(m0 + r1.len() == e);
    assert(e < es.len() && es[e] is Close);
    assert((pc as u32) as int == pc);
    assert(0 <= pc < cpos(es, m0));
    assert(nxt(es, i) == m0);
    assert(f[pc] == Inst::Split { first: (pc + 1) as u32, second: (cpos(es, m0) + 1) as u32 });
    assert(exits_to(f, ex, eb, eb, cpos(es, m0), cpos(es, e)));
    assert(gcover(ir, es, f, ex, mid.tasks@, rfl, e, eb, false));
    assert(ex.len() == top.exits.len());
    assert((ex.len() as usize) as int == eb);
    assert(an->AltNext_split as int == pc);
    assert(f[an->AltNext_split as int] == Inst::Split { first: (an->AltNext_split + 1) as u32, second: (cpos(es, m0) + 1) as u32 });
    assert(exits_to(f, ex, an->AltNext_base as int, eb, cpos(es, m0), cpos(es, m0 + r1.len())));
    assert(gcover(ir, es, f, ex, s1, fl1, m0, eb, false));
    assert(!gopt_task(s1));
    assert(gcover(ir, es, f, ex, c.tasks@, fl2, i + 1, eb, true));
    assert forall|q: int| 0 <= q < pc implies (#[trigger] c.prog.insts@[q] == top.prog.insts@[q] && (pend(
        top.tasks@,
        top.exits@,
        q,
    ) ==> pend(c.tasks@, c.exits@, q))) || c.prog.insts@[q] == f[q] by {
        lemma_psplit_push(mid.tasks@, tk, q);
        lemma_psplit_push(mid.tasks@, an, q);
        lemma_psplit_push(s1, Task::Node(bs[0]), q);
    }
    assert forall|q: int| pc <= q < cpos(es, i + 1) implies #[trigger] c.prog.insts@[q] == f[q] || (c.prog.insts@[q] == zt(
        f[q],
    ) && pend(c.tasks@, c.exits@, q)) by {
        assert(q == pc);
        lemma_psplit_push(mid.tasks@, an, q);
        lemma_psplit_push(s1, Task::Node(bs[0]), q);
    }
    lemma_agree(top.prog.insts@, c.prog.insts@, f, pc, cpos(es, i + 1), top.tasks@, top.exits@, c.tasks@, c.exits@);
    assert(glits(es, i + 1) =~= glits(es, i));
    assert(gcls(es, i + 1) =~= gcls(es, i));
    assert(subset::class_values(&c.prog) =~= subset::class_values(&top.prog));
    lemma_ngx_push(mid.tasks@, tk);
    lemma_ngx_push(mid.tasks@, an);
    lemma_ngx_push(s1, Task::Node(bs[0]));
    (i + 1, fl2)
}

/// What a popped `AltNext` task's state gives: its alternation's next
/// alternative and the rest, from its `|` to the group's `)`.
#[verifier::spinoff_prover]
pub(crate) proof fn lemma_g_next_facts<U: CodeUnit>(
    c0: Compiler<'_, U>,
    top: Compiler<'_, U>,
    mid: Compiler<'_, U>,
    node: NodeId,
    index: usize,
    split: u32,
    base: usize,
    i: int,
    fl: Seq<(bool, int, int)>,
)
    requires
        grun_start(c0),
        gstate(c0, top, i, fl, 0),
        popped(top, mid, Task::AltNext { node, index, split, base }),
    ensures
        ({
            let ir = c0.ir;
            let n = ir.nodes@;
            let es = ges(ir);
            let bs = alts(ir, node);
            let a = node.spec_index() as int;
            let x = index + 1;
            let lo = fl.last().1;
            let gx = cigt(n, bs[x].spec_index() as int, 1);
            let r2 = carest(n, bs, x + 1, a);
            let hi = i + 1 + gx.len() + r2.len();
            &&& cigw(n, a, lo, 2) && n[a].kind is Alternation
            &&& x < bs.len()
            &&& bs[x].spec_index() < a
            &&& cigw(n, bs[x].spec_index() as int, igmid(bs.subrange(0, x), lo), 1)
            &&& !(n[bs[x].spec_index() as int].kind is Alternation)
            &&& 0 <= igmid(bs.subrange(0, x), lo) <= bs[x].spec_index() < n.len()
            &&& es[i] is Bar
            &&& at(es, i + 1, gx + r2)
            &&& hi < es.len() && es[hi] is Close
            &&& nxt(es, i) == i + 1 + gx.len()
            &&& gclose(es, i) == hi
            &&& galt(es, i) == (x + 1 < bs.len())
            &&& caps_at(es, fcaps(n, bs, x, a, 1), i, hi)
            &&& 0 <= split < cpos(es, i)
            &&& gcover(ir, es, gcode(es, es.len() as int), top.exits@, mid.tasks@, fl.drop_last(), hi, base as int, false)
            &&& exits_to(gcode(es, es.len() as int), top.exits@, base as int, top.exits@.len() as int, cpos(es, i), cpos(es, hi))
            &&& gcode(es, es.len() as int)[split as int] == Inst::Split { first: (split + 1) as u32, second: (cpos(es, i) + 1) as u32 }
            &&& fl.len() == top.tasks@.len()
            &&& es.len() < 0xaaa3
            &&& 0 <= i <= es.len() - 2
        }),
{
    let ir = c0.ir;
    let n = ir.nodes@;
    let es = ges(ir);
    let f = gcode(es, es.len() as int);
    let ex = top.exits@;
    let t = Task::AltNext { node, index, split, base };
    assert(top.tasks@.last() == t);
    assert(top.tasks@.drop_last() =~= mid.tasks@);
    lemma_gcover_bounds(ir, es, f, ex, top.tasks@, fl, i, ex.len() as int, true);
    let bs = alts(ir, node);
    let a = node.spec_index() as int;
    let x = index + 1;
    let lo = fl.last().1;
    assert(cigws(n, bs, lo, a, 1));
    lemma_alt_nth(n, bs, lo, a, x);
    let bx = bs[x].spec_index() as int;
    let gx = cigt(n, bx, 1);
    let r2 = carest(n, bs, x + 1, a);
    assert(carest(n, bs, x, a) == seq![GTok::Bar] + gx + r2);
    lemma_at_split(es, i, seq![GTok::Bar] + gx, r2);
    lemma_at_split(es, i, seq![GTok::Bar], gx);
    lemma_at_one(es, i, GTok::Bar);
    lemma_at_split(es, i + 1, gx, r2);
    lemma_calt_sep(n, es, bs, x, a, i);
}

/// An `AltNext` task meets no error but for want of memory
/// ([`super::alt_ready`]).
#[verifier::spinoff_prover]
pub(crate) proof fn lemma_g_pre_next<U: CodeUnit>(
    c0: Compiler<'_, U>,
    top: Compiler<'_, U>,
    mid: Compiler<'_, U>,
    node: NodeId,
    index: usize,
    split: u32,
    base: usize,
    i: int,
    fl: Seq<(bool, int, int)>,
)
    requires
        grun_start(c0),
        gstate(c0, top, i, fl, 0),
        popped(top, mid, Task::AltNext { node, index, split, base }),
    ensures
        super::alt_ready(mid, node, index, split),
{
    let ir = c0.ir;
    let es = ges(ir);
    let f = gcode(es, es.len() as int);
    lemma_g_next_facts(c0, top, mid, node, index, split, base, i, fl);
    lemma_gcode_len(es, i);
    let k = split as int;
    assert(top.prog.insts@[k] == f[k] || (top.prog.insts@[k] == zt(f[k]) && pend(top.tasks@, top.exits@, k)));
    assert(alts(ir, node) == ir.nodes@[node.spec_index() as int].kind->Alternation_0@);
}

/// [`lemma_g_altnext`]'s code: the instructions before the `|`'s kept,
/// still waiting if they were, but the `Split` at `k0` now patched; the
/// `|`'s `Jump`, from `pc`, waiting as an exit, and the next
/// alternative's `Split` after it, waiting for its `AltNext` task `t2`
/// (`n` is where the `|`'s code ends).
#[verifier::spinoff_prover]
pub(crate) proof fn lemma_g_altnext_code<U: CodeUnit>(
    top: Compiler<'_, U>,
    mid: Compiler<'_, U>,
    c: Compiler<'_, U>,
    t: Task,
    t2: Task,
    bx: NodeId,
    f: Seq<Inst>,
    pc: int,
    n: int,
    k0: int,
)
    requires
        gagree(top.prog.insts@, f, pc, top.tasks@, top.exits@),
        top.tasks@ == mid.tasks@.push(t),
        top.exits@ == mid.exits@,
        top.prog.insts@.len() == pc,
        c.tasks@ == mid.tasks@.push(t2).push(Task::Node(bx)),
        c.exits@ == top.exits@.push(pc as u32),
        0 <= k0 < pc,
        c.prog.insts@[k0] == f[k0],
        forall|q: int| 0 <= q < pc && q != k0 ==> #[trigger] c.prog.insts@[q] == top.prog.insts@[q],
        t matches Task::AltNext { split, .. } && split as int == k0,
        n == pc + 1 || n == pc + 2,
        c.prog.insts@.len() >= n,
        c.prog.insts@[pc] == Inst::Jump(0),
        f[pc] is Jump,
        n == pc + 2 ==> (t2 matches Task::AltNext { split, .. } && split as int == pc + 1),
        n == pc + 2 ==> c.prog.insts@[pc + 1] == zt(f[pc + 1]) && f[pc + 1] is Split,
    ensures
        gagree(c.prog.insts@, f, n, c.tasks@, c.exits@),
{
    let ex = top.exits@;
    let ex2 = c.exits@;
    let s1 = mid.tasks@.push(t2);
    assert forall|q: int| 0 <= q < pc implies (#[trigger] c.prog.insts@[q] == top.prog.insts@[q] && (pend(
        top.tasks@,
        top.exits@,
        q,
    ) ==> pend(c.tasks@, c.exits@, q))) || c.prog.insts@[q] == f[q] by {
        lemma_psplit_push(mid.tasks@, t, q);
        lemma_psplit_push(mid.tasks@, t2, q);
        lemma_psplit_push(s1, Task::Node(bx), q);
        if ex.contains(q as u32) {
            let w = choose|w: int| 0 <= w < ex.len() && ex[w] == q as u32;
            assert(ex2[w] == q as u32);
        }
    }
    assert forall|q: int| pc <= q < n implies #[trigger] c.prog.insts@[q] == f[q] || (c.prog.insts@[q] == zt(f[q]) && pend(
        c.tasks@,
        c.exits@,
        q,
    )) by {
        lemma_psplit_push(mid.tasks@, t2, q);
        lemma_psplit_push(s1, Task::Node(bx), q);
        if q == pc {
            assert(ex2[ex.len() as int] == pc as u32);
        }
    }
    lemma_agree(top.prog.insts@, c.prog.insts@, f, pc, n, top.tasks@, top.exits@, c.tasks@, c.exits@);
}

/// The code of the `|` at `i` ([`lemma_g_altnext`]): its `Jump` to the
/// group's end, then the next alternative's `Split` but before the last.
#[verifier::spinoff_prover]
pub(crate) proof fn lemma_g_bar_code(es: Seq<GTok>, i: int, m1: int, hi: int, last: bool)
    requires
        0 <= i < es.len(),
        es[i] is Bar,
        nxt(es, i) == m1,
        gclose(es, i) == hi,
        galt(es, i) == !last,
        hi < es.len(),
        es.len() < 0xaaa3,
    ensures
        ({
            let f = gcode(es, es.len() as int);
            let pc = cpos(es, i);
            &&& (pc as u32) as int == pc
            &&& ((pc + 1) as u32) as int == pc + 1
            &&& f[pc] == Inst::Jump(cpos(es, hi) as u32)
            &&& !last ==> f[pc + 1] == Inst::Split { first: (pc + 2) as u32, second: (cpos(es, m1) + 1) as u32 }
            &&& cpos(es, i + 1) == pc + if last {
                1int
            } else {
                2int
            }
            &&& cpos(es, i + 1) <= f.len()
            &&& f.len() == cpos(es, es.len() as int)
        }),
{
    let f = gcode(es, es.len() as int);
    let pc = cpos(es, i);
    lemma_gcode_len(es, i);
    lemma_gcode_prefix(es, i, es.len() as int);
    lemma_gcode_len(es, es.len() as int);
    lemma_ecode_len(es, i);
    lemma_gcode_prefix(es, i + 1, es.len() as int);
    lemma_gcode_len(es, i + 1);
    assert(f[pc + 0] == ecode(es, i)[0]);
    if !last {
        assert(f[pc + 1] == ecode(es, i)[1]);
    }
}

/// An `AltNext` task moves [`gstate`] on past its `|`: the alternative's
/// exit `Jump`, still to patch; the `Split` before it patched; the next
/// alternative's `Split`, still to patch, but before the last; and the
/// tasks of the next alternative and of the rest ([`super::alt_nexted`]).
#[verifier::spinoff_prover]
pub(crate) proof fn lemma_g_altnext<U: CodeUnit>(
    c0: Compiler<'_, U>,
    top: Compiler<'_, U>,
    mid: Compiler<'_, U>,
    c: Compiler<'_, U>,
    node: NodeId,
    index: usize,
    split: u32,
    base: usize,
    i: int,
    fl: Seq<(bool, int, int)>,
) -> (r: (int, Seq<(bool, int, int)>))
    requires
        grun_start(c0),
        gstate(c0, top, i, fl, 0),
        popped(top, mid, Task::AltNext { node, index, split, base }),
        super::alt_nexted(mid, c, node, index, split, base),
        c.ir == mid.ir,
        c.guard == mid.guard,
    ensures
        gstate(c0, c, r.0, r.1, 0),
{
    hide(gagree);
    let ir = c0.ir;
    let n = ir.nodes@;
    let es = ges(ir);
    let f = gcode(es, es.len() as int);
    let ex = top.exits@;
    let t = Task::AltNext { node, index, split, base };
    assert(top.tasks@.last() == t);
    assert(top.tasks@.drop_last() =~= mid.tasks@);
    lemma_g_next_facts(c0, top, mid, node, index, split, base, i, fl);
    let bs = alts(ir, node);
    let a = node.spec_index() as int;
    let x = index + 1;
    let lo = fl.last().1;
    let rfl = fl.drop_last();
    let bx = bs[x].spec_index() as int;
    let gx = cigt(n, bx, 1);
    let r2 = carest(n, bs, x + 1, a);
    let m1 = i + 1 + gx.len();
    let hi = m1 + r2.len();
    let last = x + 1 == bs.len();
    let pc = cpos(es, i);
    lemma_at_split(es, i + 1, gx, r2);
    // The next alternative's capturing groups, then the rest's.
    assert(fcaps(n, bs, x, a, 1) == igcaps(n, bx, 1) + fcaps(n, bs, x + 1, a, 1));
    assert(gnr(es, i + 1) == gnr(es, i));
    cg_pcre2_syntax::subset::lemma_igcaps_len(n, bx, igmid(bs.subrange(0, x), lo), 1);
    lemma_gnr_at(es, i + 1, gx);
    lemma_caps_split(es, igcaps(n, bx, 1), fcaps(n, bs, x + 1, a, 1), i + 1, m1, hi);
    assert(es[m1] is Bar || (last && m1 == hi));
    lemma_gcode_prefix(es, i + 1, m1);
    lemma_gcode_prefix(es, i + 1, hi);
    // The `|`'s code: its `Jump` to the group's end, then the next
    // alternative's `Split` but before the last.
    lemma_g_bar_code(es, i, m1, hi, last);
    // The `Split` before the alternative, patched.
    let k0 = split as int;
    assert(top.prog.insts@[k0] == f[k0] || (top.prog.insts@[k0] == zt(f[k0]) && pend(top.tasks@, top.exits@, k0))) by {
        reveal(gagree);
    }
    assert(top.prog.insts@[k0]->Split_first == (split + 1) as u32);
    assert(c.prog.insts@[k0] == f[k0]);
    let t2 = if last {
        Task::AltEnd { base, then: false }
    } else {
        Task::AltNext { node, index: x as usize, split: (pc + 1) as u32, base }
    };
    let s1 = mid.tasks@.push(t2);
    assert(c.tasks@ == s1.push(Task::Node(bs[x])));
    let fl1 = rfl.push((false, lo, 2int));
    let fl2 = fl1.push((false, igmid(bs.subrange(0, x), lo), 1int));
    let ex2 = c.exits@;
    assert(ex2 == ex.push(pc as u32));
    assert(ex.len() == top.exits.len());
    assert((base as int) <= ex.len());
    // What follows the next alternative: the rest, or the group's end.
    lemma_gcover_ex(ir, es, f, ex, ex2, mid.tasks@, rfl, hi, base as int, false);
    assert forall|q: int| base <= q < ex2.len() implies (#[trigger] ex2[q]) < cpos(es, m1) && f[ex2[q] as int] == Inst::Jump(
        cpos(es, hi) as u32,
    ) by {
        if q < ex.len() {
            assert(ex2[q] == ex[q]);
        }
    }
    assert(s1.drop_last() =~= mid.tasks@);
    assert(fl1.drop_last() =~= rfl);
    assert(c.tasks@.drop_last() =~= s1);
    assert(fl2.drop_last() =~= fl1);
    if last {
        assert(m1 == hi);
        assert(exits_to(f, ex2, base as int, ex2.len() as int, cpos(es, hi), cpos(es, hi)));
        assert(gcover(ir, es, f, ex2, mid.tasks@, rfl, m1, base as int, false));
        assert(es[m1] is Close);
    } else {
        assert(bs.len() == ir.nodes@[a].kind->Alternation_0.len());
        assert((x as usize) as int == x);
        assert(t2->AltNext_index as int == x);
        assert(t2->AltNext_split as int == pc + 1);
        assert(t2->AltNext_base == base);
        assert(at(es, m1, carest(n, bs, t2->AltNext_index + 1, a)));
        assert(0 <= t2->AltNext_split < cpos(es, m1));
        assert(f[t2->AltNext_split as int] == Inst::Split { first: (t2->AltNext_split + 1) as u32, second: (cpos(es, m1) + 1) as u32 });
        assert(exits_to(f, ex2, base as int, ex2.len() as int, cpos(es, m1), cpos(es, m1 + r2.len())));
    }
    assert(gcover(ir, es, f, ex2, s1, fl1, m1, ex2.len() as int, false));
    assert(!gopt_task(s1));
    assert(gcover(ir, es, f, ex2, c.tasks@, fl2, i + 1, ex2.len() as int, true));
    lemma_g_altnext_code(top, mid, c, t, t2, bs[x], f, pc, cpos(es, i + 1), k0);
    assert(glits(es, i + 1) =~= glits(es, i));
    assert(gcls(es, i + 1) =~= gcls(es, i));
    assert(subset::class_values(&c.prog) =~= subset::class_values(&top.prog));
    lemma_ngx_push(mid.tasks@, t);
    lemma_ngx_push(mid.tasks@, t2);
    lemma_ngx_push(s1, Task::Node(bs[x]));
    (i + 1, fl2)
}

/// [`run`](Compiler::run) on a pattern of alternatives and groups, its
/// root's task pushed: at the outer `(`, the root the outer group's
/// body.
#[verifier::spinoff_prover]
pub(crate) proof fn lemma_g_start<U: CodeUnit>(c0: Compiler<'_, U>, c: Compiler<'_, U>)
    requires
        grun_start(c0),
        c.tasks@ == seq![Task::Node(c0.ir.root)],
        c.prog == c0.prog,
        c.ir == c0.ir,
        c.adv == c0.adv,
        c.exits == c0.exits,
        c.depth == c0.depth,
        c.guard == c0.guard,
    ensures
        gstate(c0, c, 0, seq![(true, 0int, 2int)], 0),
{
    let ir = c0.ir;
    let n = ir.nodes@;
    let es = ges(ir);
    let f = gcode(es, es.len() as int);
    let ts = cg_pcre2_syntax::subset::ir_cgtoks(ir);
    let r = ir.root.spec_index() as int;
    let fl = seq![(true, 0int, 2int)];
    assert(es == seq![GTok::Open(false)] + ts + seq![GTok::Close(false)]);
    lemma_at_split(es, 0, seq![GTok::Open(false)] + ts, seq![GTok::Close(false)]);
    lemma_at_split(es, 0, seq![GTok::Open(false)], ts);
    assert(es.subrange(0, es.len() as int) =~= es);
    assert(at(es, 0, es));
    assert(es[0] == GTok::Open(false));
    assert(es[es.len() - 1] == GTok::Close(false));
    // The outer `)` closes the outer `(`, which is not optional.
    lemma_cskip_tree(n, es, r, 2, 1);
    assert(gcl(es, 1, 0) == gcl(es, es.len() - 1, 0));
    assert(!gopt(es, 0));
    assert(c.tasks@.drop_last() =~= Seq::<Task>::empty());
    assert(fl.drop_last() =~= Seq::<(bool, int, int)>::empty());
    // The pattern's capturing groups are numbered 1 on by their `(`s.
    lemma_gcaps_count::<U>(ir);
    assert(igcaps(n, r, 2) =~= nums(gnr(es, 1), gnr(es, es.len() - 1) - gnr(es, 1)));
    assert(gcover(ir, es, f, c.exits@, Seq::empty(), Seq::empty(), es.len() - 1, 0, false));
    assert(gcover(ir, es, f, c.exits@, c.tasks@, fl, 0, c.exits@.len() as int, true));
    assert(glits(es, 0) =~= Seq::<Seq<u32>>::empty());
    assert(gcls(es, 0) =~= Seq::<ISet<u32>>::empty());
    assert(subset::lit_values(&c.prog) =~= Seq::<Seq<u32>>::empty());
    assert(subset::class_values(&c.prog) =~= Seq::<ISet<u32>>::empty());
    assert(ngx(c.tasks@) == 0) by {
        assert(ngx(Seq::<Task>::empty()) == 0);
    }
}

/// A [`gstate`] with no task left has compiled the whole program: the
/// outer `)` is all that is left, and nothing waits to be patched.
#[verifier::spinoff_prover]
pub(crate) proof fn lemma_g_done<U: CodeUnit>(c0: Compiler<'_, U>, c: Compiler<'_, U>, i: int, fl: Seq<(bool, int, int)>, h: int)
    requires
        grun_start(c0),
        gstate(c0, c, i, fl, h),
        c.tasks@.len() == 0,
    ensures
        c.prog.insts@ == gcode(ges(c0.ir), ges(c0.ir).len() as int),
        subset::lit_values(&c.prog) == glits(ges(c0.ir), ges(c0.ir).len() as int),
        subset::class_values(&c.prog) == gcls(ges(c0.ir), ges(c0.ir).len() as int),
        c.exits@.len() == 0,
        c.depth == 0,
        c.prog.regs == ncap(cg_pcre2_syntax::subset::ir_cgtoks(c0.ir)),
        c.prog.insts@.len() + 2 < subset::CODE_MAX,
{
    let ir = c0.ir;
    let es = ges(ir);
    let len = es.len() as int;
    let f = gcode(es, len);
    assert(i == len - 1);
    assert(es[len - 1] == GTok::Close(false));
    // The outer `)` closes the outer `(`, which does not capture.
    let ts = cg_pcre2_syntax::subset::ir_cgtoks(ir);
    assert(es.subrange(1, 1 + ts.len() as int) =~= ts);
    lemma_cskip_tree(ir.nodes@, es, ir.root.spec_index() as int, 2, 1);
    assert(gcl(es, 1, 0) == gcl(es, len - 1, 0));
    lemma_gop_close(es, 0);
    lemma_gcaps_count::<U>(ir);
    assert(esize(es, len - 1) == 0);
    lemma_gcode_len(es, len);
    lemma_gcode_len(es, len - 1);
    assert forall|k: int| 0 <= k < cpos(es, i) implies #[trigger] c.prog.insts@[k] == f[k] by {
        assert(!psplit(c.tasks@, k));
        assert(!c.exits@.contains(k as u32));
    }
    assert(c.prog.insts@ =~= f);
    assert(glits(es, len) =~= glits(es, len - 1));
    assert(gcls(es, len) =~= gcls(es, len - 1));
}

/// What a popped `Node` task of a capturing group (node `k`, of body
/// `k - 1`) reads: its elements, `(`, the body's and `)`, from `p`, after
/// its own `(` if it is a group's body; the `)` closes the `(`, which
/// captures, is numbered one more than the capturing `(`s before it, and
/// compiles first to the `RegSavePos` of the next register.
#[verifier::spinoff_prover]
pub(crate) proof fn lemma_cap_facts<U: CodeUnit>(
    c0: Compiler<'_, U>,
    top: Compiler<'_, U>,
    mid: Compiler<'_, U>,
    id: NodeId,
    i: int,
    fl: Seq<(bool, int, int)>,
)
    requires
        grun_start(c0),
        gstate(c0, top, i, fl, 0),
        popped(top, mid, Task::Node(id)),
        c0.ir.nodes@[id.spec_index() as int].kind is Capture,
    ensures
        ({
            let ir = c0.ir;
            let n = ir.nodes@;
            let es = ges(ir);
            let f = gcode(es, es.len() as int);
            let k = id.spec_index() as int;
            let p = i + if fl.last().0 { 1int } else { 0int };
            let b = cigt(n, k - 1, 2);
            let e1 = p + 1 + b.len();
            let group = n[k].kind->Capture_group;
            &&& fl.len() == top.tasks@.len()
            &&& n[k].kind->Capture_child.spec_index() == k - 1
            &&& cigw(n, k - 1, fl.last().1, 2)
            &&& at(es, p + 1, b)
            &&& 0 <= p && e1 < es.len() && es[p] == GTok::Open(true) && es[e1] == GTok::Close(false)
            &&& gcap(es, e1) && gop(es, e1) == p
            &&& caps_at(es, igcaps(n, k - 1, 2), p + 1, e1)
            &&& group as int == gnr(es, p) + 1 && gnr(es, p + 1) == gnr(es, p) + 1 && gnr(es, e1 + 1) == gnr(es, e1)
            &&& gnr(es, p) == gnr(es, i) && mid.prog.regs as int == gnr(es, p)
            &&& cpos(es, p) == cpos(es, i) && glits(es, p) == glits(es, i) && gcls(es, p) == gcls(es, i)
            &&& !gopt(es, p)
            &&& f[cpos(es, i)] == Inst::RegSavePos { reg: mid.prog.regs }
            &&& mid.prog.insts@.len() == cpos(es, i)
            &&& es.len() < 0xaaa3
            &&& !(n[k - 1].kind is Alternation) ==> !galt(es, p) && cpos(es, p + 1) == cpos(es, i) + 1 && glits(es, p + 1)
                == glits(es, p) && gcls(es, p + 1) == gcls(es, p)
            &&& gcover(ir, es, f, top.exits@, mid.tasks@, fl.drop_last(), e1 + 1, top.exits@.len() as int, false)
        }),
{
    let ir = c0.ir;
    let n = ir.nodes@;
    let es = ges(ir);
    let f = gcode(es, es.len() as int);
    let ex = top.exits@;
    let eb = ex.len() as int;
    let k = id.spec_index() as int;
    let op = fl.last().0;
    let lo = fl.last().1;
    let cls = fl.last().2;
    let o: int = if op { 1 } else { 0 };
    assert(top.tasks@.last() == Task::Node(id));
    assert(top.tasks@.drop_last() =~= mid.tasks@);
    lemma_igw_class(n, k, lo, cls);
    let group = n[k].kind->Capture_group;
    let b = cigt(n, k - 1, 2);
    let g = cigt(n, k, cls);
    assert(g == seq![GTok::Open(true)] + b + seq![GTok::Close(false)]);
    let p = i + o;
    if op {
        lemma_cskip_tree(n, es, k, cls, p);
        lemma_open_plain(es, i, g);
    }
    lemma_at_split(es, p, seq![GTok::Open(true)] + b, seq![GTok::Close(false)]);
    lemma_at_split(es, p, seq![GTok::Open(true)], b);
    lemma_at_one(es, p, GTok::Open(true));
    let e1 = p + 1 + b.len();
    lemma_at_one(es, e1, GTok::Close(false));
    lemma_gcover_bounds(ir, es, f, ex, top.tasks@, fl, i, eb, true);
    // The group's `)` closes its `(`, which captures and is not optional;
    // its number is one more than the capturing `(`s before it, the
    // body's are after it.
    lemma_cskip_tree(n, es, k - 1, 2, p + 1);
    assert(gcl(es, p + 1, 0) == gcl(es, e1, 0));
    assert(!gopt(es, p));
    lemma_gop_close(es, p);
    assert(gcap(es, e1));
    assert(igcaps(n, k, cls) == seq![group] + igcaps(n, k - 1, 2));
    lemma_caps_first(es, group, igcaps(n, k - 1, 2), p, e1 + 1);
    assert(gnr(es, e1 + 1) == gnr(es, e1));
    assert(caps_at(es, igcaps(n, k - 1, 2), p + 1, e1));
    assert(gnr(es, p) == gnr(es, i));
    // The `(`'s code: its `RegSavePos`, then a `Split` if its body has
    // alternatives.
    let pc = cpos(es, i);
    assert(cpos(es, p) == pc);
    lemma_gcode_prefix(es, p, es.len() as int);
    lemma_gcode_len(es, es.len() as int);
    lemma_gcode_len(es, p);
    lemma_gcode_len(es, i);
    lemma_ecode_len(es, p);
    assert(f[pc + 0] == ecode(es, p)[0]);
    assert(ecode(es, p)[0] == Inst::RegSavePos { reg: gnr(es, p) as u32 });
    lemma_gnr_mono(es, 0, p);
    assert(es.len() < 0xaaa3);
    if !(n[k - 1].kind is Alternation) {
        assert(tdepth(n, k - 1, 2) == 0);
        assert(gnext(es, p + 1, 0) == gnext(es, e1, 0));
        assert(!galt(es, p));
        assert(glits(es, p + 1) =~= glits(es, p));
        assert(gcls(es, p + 1) =~= gcls(es, p));
    }
}

/// A `Node` task of a capturing group moves [`gstate`] on into its body:
/// its `(`'s `RegSavePos` in the next register, then, for a body of
/// alternatives, the `(`'s `Split` still to come (`h`); the body's task,
/// and the group's `CaptureEnd` and exit ([`super::gentered`]).
#[verifier::spinoff_prover]
pub(crate) proof fn lemma_g_cap<U: CodeUnit>(
    c0: Compiler<'_, U>,
    top: Compiler<'_, U>,
    mid: Compiler<'_, U>,
    c: Compiler<'_, U>,
    id: NodeId,
    i: int,
    fl: Seq<(bool, int, int)>,
) -> (r: (int, Seq<(bool, int, int)>, int))
    requires
        grun_start(c0),
        gstate(c0, top, i, fl, 0),
        popped(top, mid, Task::Node(id)),
        c0.ir.nodes@[id.spec_index() as int].kind is Capture,
        super::gentered(mid, c, id),
        c.ir == mid.ir,
    ensures
        gstate(c0, c, r.0, r.1, r.2),
{
    let ir = c0.ir;
    let n = ir.nodes@;
    let es = ges(ir);
    let f = gcode(es, es.len() as int);
    let ex = top.exits@;
    let eb = ex.len() as int;
    let k = id.spec_index() as int;
    let op = fl.last().0;
    let lo = fl.last().1;
    let cls = fl.last().2;
    let o: int = if op { 1 } else { 0 };
    let tk = Task::Node(id);
    assert(top.tasks@.last() == tk);
    assert(top.tasks@.drop_last() =~= mid.tasks@);
    let rfl = fl.drop_last();
    lemma_cap_facts(c0, top, mid, id, i, fl);
    let group = n[k].kind->Capture_group;
    let ch = n[k].kind->Capture_child;
    let b = cigt(n, k - 1, 2);
    let p = i + o;
    let e1 = p + 1 + b.len();
    let reg = mid.prog.regs;
    let pc = cpos(es, i);
    let alt = n[k - 1].kind is Alternation;
    let ce = Task::CaptureEnd { group, reg, start: pc as u32 };
    let s1 = mid.tasks@.push(Task::GroupExit);
    let s2 = s1.push(ce);
    assert(c.tasks@ == s2.push(Task::Node(ch)));
    let fl1 = rfl.push((false, 0int, 0int));
    let fl2 = fl1.push((false, 0int, 0int));
    let j = if alt { p } else { p + 1 };
    let h2: int = if alt { 1 } else { 0 };
    let fl3 = fl2.push((alt, lo, 2int));
    assert(s1.drop_last() =~= mid.tasks@);
    assert(s2.drop_last() =~= s1);
    assert(c.tasks@.drop_last() =~= s2);
    assert(fl1.drop_last() =~= rfl);
    assert(fl2.drop_last() =~= fl1);
    assert(fl3.drop_last() =~= fl2);
    assert(ch.spec_index() == k - 1);
    assert(gcover(ir, es, f, ex, s1, fl1, e1, eb, true));
    assert(gcover(ir, es, f, ex, s2, fl2, e1, eb, false));
    assert(gcover(ir, es, f, ex, c.tasks@, fl3, j, eb, true));
    assert(c.prog.insts@ == top.prog.insts@.push(Inst::RegSavePos { reg }));
    assert forall|q: int| 0 <= q < pc implies (#[trigger] c.prog.insts@[q] == top.prog.insts@[q] && (pend(
        top.tasks@,
        top.exits@,
        q,
    ) ==> pend(c.tasks@, c.exits@, q))) || c.prog.insts@[q] == f[q] by {
        lemma_psplit_push(mid.tasks@, tk, q);
        lemma_psplit_push(mid.tasks@, Task::GroupExit, q);
        lemma_psplit_push(s1, ce, q);
        lemma_psplit_push(s2, Task::Node(ch), q);
    }
    assert(cpos(es, j) + h2 == pc + 1);
    lemma_agree(top.prog.insts@, c.prog.insts@, f, pc, pc + 1, top.tasks@, top.exits@, c.tasks@, c.exits@);
    lemma_ngx_push(mid.tasks@, tk);
    lemma_ngx_push(mid.tasks@, Task::GroupExit);
    lemma_ngx_push(s1, ce);
    lemma_ngx_push(s2, Task::Node(ch));
    (j, fl3, h2)
}

/// A `CaptureEnd` task meets no error but for want of memory: no group
/// is called, and there is room for its `Capture`.
pub(crate) proof fn lemma_g_pre_cend<U: CodeUnit>(
    c0: Compiler<'_, U>,
    top: Compiler<'_, U>,
    mid: Compiler<'_, U>,
    task: Task,
    i: int,
    fl: Seq<(bool, int, int)>,
)
    requires
        grun_start(c0),
        gstate(c0, top, i, fl, 0),
        popped(top, mid, task),
        task is CaptureEnd,
    ensures
        super::cend_ready(mid),
{
    let es = ges(c0.ir);
    lemma_gcode_len(es, i);
    if i >= 1 {
        lemma_gtables_bound(es, i);
    }
}

/// A `CaptureEnd` task moves [`gstate`] into its group's `)`: the
/// group's `Capture`, its `GroupExit` still to read the `)` (`h`)
/// ([`super::cended`]).
#[verifier::spinoff_prover]
pub(crate) proof fn lemma_g_cend<U: CodeUnit>(
    c0: Compiler<'_, U>,
    top: Compiler<'_, U>,
    mid: Compiler<'_, U>,
    c: Compiler<'_, U>,
    group: u32,
    reg: u32,
    start: u32,
    i: int,
    fl: Seq<(bool, int, int)>,
)
    requires
        grun_start(c0),
        gstate(c0, top, i, fl, 0),
        popped(top, mid, Task::CaptureEnd { group, reg, start }),
        super::cended(mid, c, group, reg),
        c.ir == mid.ir,
    ensures
        gstate(c0, c, i, fl.drop_last(), 1),
{
    let ir = c0.ir;
    let es = ges(ir);
    let f = gcode(es, es.len() as int);
    let t = Task::CaptureEnd { group, reg, start };
    assert(top.tasks@.last() == t);
    assert(top.tasks@.drop_last() =~= mid.tasks@);
    lemma_gcover_bounds(ir, es, f, top.exits@, top.tasks@, fl, i, top.exits@.len() as int, true);
    let pc = cpos(es, i);
    lemma_gcode_prefix(es, i, es.len() as int);
    lemma_gcode_len(es, es.len() as int);
    lemma_gcode_len(es, i);
    lemma_ecode_len(es, i);
    lemma_gnr_mono(es, 0, gop(es, i));
    assert(es.len() < 0xaaa3);
    assert(f[pc + 0] == ecode(es, i)[0]);
    assert(f[pc] == Inst::Capture { group, reg });
    assert forall|q: int| 0 <= q < pc implies (#[trigger] c.prog.insts@[q] == top.prog.insts@[q] && (pend(
        top.tasks@,
        top.exits@,
        q,
    ) ==> pend(c.tasks@, c.exits@, q))) || c.prog.insts@[q] == f[q] by {
        lemma_psplit_push(mid.tasks@, t, q);
    }
    lemma_agree(top.prog.insts@, c.prog.insts@, f, pc, pc + 1, top.tasks@, top.exits@, c.tasks@, c.exits@);
    lemma_ngx_push(mid.tasks@, t);
    assert(subset::class_values(&c.prog) =~= subset::class_values(&top.prog));
    assert(subset::lit_values(&c.prog) =~= subset::lit_values(&top.prog));
}

/// What a popped `Node` task of a group made optional (node `k`, its
/// group `k - 1` of body `k - 2`) reads: its elements, `(`, the body's
/// and `)?`, from `p`, after its own `(` if it is a group's body; the
/// `)?` closes the `(`, which compiles first to the `Split` past the
/// group; and there is room for that `Split`.
#[verifier::spinoff_prover]
pub(crate) proof fn lemma_orep_facts<U: CodeUnit>(
    c0: Compiler<'_, U>,
    top: Compiler<'_, U>,
    mid: Compiler<'_, U>,
    id: NodeId,
    i: int,
    fl: Seq<(bool, int, int)>,
)
    requires
        grun_start(c0),
        gstate(c0, top, i, fl, 0),
        popped(top, mid, Task::Node(id)),
        cg_pcre2_syntax::subset::igopt_at(c0.ir.nodes@, id.spec_index() as int),
    ensures
        ({
            let ir = c0.ir;
            let n = ir.nodes@;
            let es = ges(ir);
            let f = gcode(es, es.len() as int);
            let k = id.spec_index() as int;
            let p = i + if fl.last().0 { 1int } else { 0int };
            let b = cigt(n, k - 2, 2);
            let e1 = p + 1 + b.len();
            &&& fl.len() == top.tasks@.len()
            &&& n[k].kind->Repeat_0.child.spec_index() == k - 1
            &&& cigw(n, k - 1, fl.last().1, 0) && (n[k - 1].kind is Group || n[k - 1].kind is Capture)
            &&& cigt(n, k - 1, 0).drop_last() == seq![GTok::Open(n[k - 1].kind is Capture)] + b
            &&& cigt(n, k - 1, 0).len() == b.len() + 2
            &&& igcaps(n, k, fl.last().2) == igcaps(n, k - 1, 0)
            &&& caps_at(es, igcaps(n, k - 1, 0), p, e1 + 1)
            &&& at(es, p, seq![GTok::Open(n[k - 1].kind is Capture)] + b)
            &&& 0 <= p && e1 + 1 < es.len() && es[p] == GTok::Open(n[k - 1].kind is Capture) && es[e1] == GTok::Close(true)
            &&& cpos(es, i) < f.len()
            &&& gclose(es, p) == e1 && gop(es, e1) == p && gopt(es, p)
            &&& cpos(es, p) == cpos(es, i) && gnr(es, p) == gnr(es, i)
            &&& glits(es, p) == glits(es, i) && gcls(es, p) == gcls(es, i)
            &&& f[cpos(es, p)] == opt_split(es, p)
            &&& mid.prog.insts@.len() == cpos(es, i)
            &&& es.len() < 0xaaa3
            &&& super::opt_rep_ok(mid, n[k].kind->Repeat_0)
            &&& gcover(ir, es, f, top.exits@, mid.tasks@, fl.drop_last(), e1 + 1, top.exits@.len() as int, false)
        }),
{
    let ir = c0.ir;
    let es = ges(ir);
    let f = gcode(es, es.len() as int);
    let ex = top.exits@;
    let eb = ex.len() as int;
    let o: int = if fl.last().0 { 1 } else { 0 };
    let p = i + o;
    let e1 = p + 1 + cigt(ir.nodes@, id.spec_index() as int - 2, 2).len();
    lemma_orep_toks(c0, top, mid, id, i, fl);
    lemma_gcover_bounds(ir, es, f, ex, top.tasks@, fl, i, eb, true);
    lemma_gcover_bounds(ir, es, f, ex, mid.tasks@, fl.drop_last(), e1 + 1, eb, false);
    lemma_gcode_len(es, i);
    // The `(`'s code opens with the `Split` past the group.
    lemma_gcode_prefix(es, p, es.len() as int);
    lemma_gcode_len(es, es.len() as int);
    lemma_ecode_len(es, p);
    lemma_gcode_prefix(es, p + 1, es.len() as int);
    assert(f[cpos(es, p) + 0] == ecode(es, p)[0]);
}

/// [`lemma_orep_facts`]'s tokens: the group's elements from `p` and the
/// `)?` closing its optional `(`. A lemma of its own so that the token
/// sequences' concatenations stay out of the code facts' context.
#[verifier::spinoff_prover]
proof fn lemma_orep_toks<U: CodeUnit>(
    c0: Compiler<'_, U>,
    top: Compiler<'_, U>,
    mid: Compiler<'_, U>,
    id: NodeId,
    i: int,
    fl: Seq<(bool, int, int)>,
)
    requires
        grun_start(c0),
        gstate(c0, top, i, fl, 0),
        popped(top, mid, Task::Node(id)),
        cg_pcre2_syntax::subset::igopt_at(c0.ir.nodes@, id.spec_index() as int),
    ensures
        ({
            let ir = c0.ir;
            let n = ir.nodes@;
            let es = ges(ir);
            let k = id.spec_index() as int;
            let p = i + if fl.last().0 { 1int } else { 0int };
            let b = cigt(n, k - 2, 2);
            let e1 = p + 1 + b.len();
            &&& fl.len() == top.tasks@.len()
            &&& n[k].kind->Repeat_0.child.spec_index() == k - 1
            &&& cigw(n, k - 1, fl.last().1, 0) && (n[k - 1].kind is Group || n[k - 1].kind is Capture)
            &&& cigt(n, k - 1, 0).drop_last() == seq![GTok::Open(n[k - 1].kind is Capture)] + b
            &&& cigt(n, k - 1, 0).len() == b.len() + 2
            &&& igcaps(n, k, fl.last().2) == igcaps(n, k - 1, 0)
            &&& caps_at(es, igcaps(n, k - 1, 0), p, e1 + 1)
            &&& at(es, p, seq![GTok::Open(n[k - 1].kind is Capture)] + b)
            &&& 0 <= p && es[p] == GTok::Open(n[k - 1].kind is Capture) && es[e1] == GTok::Close(true)
            &&& gclose(es, p) == e1 && gop(es, e1) == p && gopt(es, p)
            &&& glits(es, p) == glits(es, i) && gcls(es, p) == gcls(es, i)
            &&& cpos(es, p) == cpos(es, i) && gnr(es, p) == gnr(es, i)
            &&& mid.prog.insts@.len() == cpos(es, i)
            &&& es.len() < 0xaaa3
            &&& super::opt_rep_ok(mid, n[k].kind->Repeat_0)
            &&& gcover(ir, es, gcode(es, es.len() as int), top.exits@, top.tasks@, fl, i, top.exits@.len() as int, true)
            &&& gcover(ir, es, gcode(es, es.len() as int), top.exits@, mid.tasks@, fl.drop_last(), e1 + 1, top.exits@.len() as int, false)
        }),
{
    let ir = c0.ir;
    let n = ir.nodes@;
    let es = ges(ir);
    let k = id.spec_index() as int;
    let op = fl.last().0;
    let lo = fl.last().1;
    let cls = fl.last().2;
    let o: int = if op { 1 } else { 0 };
    assert(top.tasks@.last() == Task::Node(id));
    assert(top.tasks@.drop_last() =~= mid.tasks@);
    lemma_g_pre_node(c0, top, mid, id, i, fl, 0);
    lemma_igw_class(n, k, lo, cls);
    assert(cigw(n, k - 1, lo, 0));
    let b = cigt(n, k - 2, 2);
    let g = cigt(n, k, cls);
    let gg = cigt(n, k - 1, 0);
    assert(g == seq![GTok::Open(n[k - 1].kind is Capture)] + b + seq![GTok::Close(true)]);
    assert(gg == seq![GTok::Open(n[k - 1].kind is Capture)] + b + seq![GTok::Close(false)]);
    assert(gg.drop_last() =~= seq![GTok::Open(n[k - 1].kind is Capture)] + b);
    let p = i + o;
    if op {
        lemma_cskip_tree(n, es, k, cls, p);
        lemma_open_plain(es, i, g);
    }
    lemma_at_split(es, p, seq![GTok::Open(n[k - 1].kind is Capture)] + b, seq![GTok::Close(true)]);
    lemma_at_split(es, p, seq![GTok::Open(n[k - 1].kind is Capture)], b);
    lemma_at_one(es, p, GTok::Open(n[k - 1].kind is Capture));
    let e1 = p + 1 + b.len();
    lemma_at_one(es, e1, GTok::Close(true));
    // The group's `)?` closes its `(`, which is optional.
    lemma_cskip_tree(n, es, k - 2, 2, p + 1);
    assert(gcl(es, p + 1, 0) == gcl(es, e1, 0));
    assert(gclose(es, p) == e1);
    lemma_gop_close(es, p);
    assert(cpos(es, p) == cpos(es, i));
    assert(gnr(es, p) == gnr(es, i));
}

/// A `Node` task of a group made optional moves [`gstate`] into the
/// group's `(`: its own `(` first, if it is a group's body, then the
/// `Split` past the group, its exit still to patch; the `LoopEnd` task
/// that patches it after the group's `)?`, and the group's task
/// ([`super::opt_repeated`]).
#[verifier::spinoff_prover]
pub(crate) proof fn lemma_g_orep<U: CodeUnit>(
    c0: Compiler<'_, U>,
    top: Compiler<'_, U>,
    mid: Compiler<'_, U>,
    c: Compiler<'_, U>,
    id: NodeId,
    i: int,
    fl: Seq<(bool, int, int)>,
) -> (r: (int, Seq<(bool, int, int)>))
    requires
        grun_start(c0),
        gstate(c0, top, i, fl, 0),
        popped(top, mid, Task::Node(id)),
        cg_pcre2_syntax::subset::igopt_at(c0.ir.nodes@, id.spec_index() as int),
        super::gentered(mid, c, id),
        c.ir == mid.ir,
    ensures
        gstate(c0, c, r.0, r.1, 1),
{
    let ir = c0.ir;
    let n = ir.nodes@;
    let es = ges(ir);
    let f = gcode(es, es.len() as int);
    let ex = top.exits@;
    let eb = ex.len() as int;
    let k = id.spec_index() as int;
    let op = fl.last().0;
    let lo = fl.last().1;
    let o: int = if op { 1 } else { 0 };
    let tk = Task::Node(id);
    assert(top.tasks@.last() == tk);
    assert(top.tasks@.drop_last() =~= mid.tasks@);
    let rfl = fl.drop_last();
    lemma_orep_facts(c0, top, mid, id, i, fl);
    let rp = n[k].kind->Repeat_0;
    let ch = rp.child;
    let b = cigt(n, k - 2, 2);
    let p = i + o;
    let e1 = p + 1 + b.len();
    let pc = cpos(es, i);
    assert((pc as u32) as int == pc);
    let le = Task::LoopEnd(super::Loop::Optional { split: pc as u32, greedy: true });
    let s1 = mid.tasks@.push(le);
    assert(c.tasks@ == s1.push(Task::Node(ch)));
    let fl1 = rfl.push((false, 0int, 0int));
    let fl2 = fl1.push((false, lo, 0int));
    assert(s1.drop_last() =~= mid.tasks@);
    assert(c.tasks@.drop_last() =~= s1);
    assert(fl1.drop_last() =~= rfl);
    assert(fl2.drop_last() =~= fl1);
    assert(gcover(ir, es, f, ex, s1, fl1, e1 + 1, eb, false));
    assert(gcover(ir, es, f, ex, c.tasks@, fl2, p, eb, true));
    assert(c.prog.insts@ == top.prog.insts@.push(Inst::Split { first: (pc + 1) as u32, second: 0 }));
    assert forall|q: int| 0 <= q < pc implies (#[trigger] c.prog.insts@[q] == top.prog.insts@[q] && (pend(
        top.tasks@,
        top.exits@,
        q,
    ) ==> pend(c.tasks@, c.exits@, q))) || c.prog.insts@[q] == f[q] by {
        lemma_psplit_push(mid.tasks@, tk, q);
        lemma_psplit_push(mid.tasks@, le, q);
        lemma_psplit_push(s1, Task::Node(ch), q);
    }
    assert forall|q: int| pc <= q < pc + 1 implies #[trigger] c.prog.insts@[q] == f[q] || (c.prog.insts@[q] == zt(f[q]) && pend(
        c.tasks@,
        c.exits@,
        q,
    )) by {
        lemma_psplit_push(mid.tasks@, le, q);
        lemma_psplit_push(s1, Task::Node(ch), q);
    }
    lemma_agree(top.prog.insts@, c.prog.insts@, f, pc, pc + 1, top.tasks@, top.exits@, c.tasks@, c.exits@);
    lemma_ngx_push(mid.tasks@, tk);
    lemma_ngx_push(mid.tasks@, le);
    lemma_ngx_push(s1, Task::Node(ch));
    assert(subset::class_values(&c.prog) =~= subset::class_values(&top.prog));
    assert(subset::lit_values(&c.prog) =~= subset::lit_values(&top.prog));
    (p, fl2)
}

/// A `Node` task of an optional group ([`gopt_task`]), the `Split` past
/// it emitted, moves [`gstate`] on into its body: for a body of
/// alternatives, the `(`'s `Split` of its first alternative still to come
/// (`h`); the body's task and the group's exit ([`super::gentered`]).
#[verifier::spinoff_prover]
pub(crate) proof fn lemma_g_ogroup<U: CodeUnit>(
    c0: Compiler<'_, U>,
    top: Compiler<'_, U>,
    mid: Compiler<'_, U>,
    c: Compiler<'_, U>,
    id: NodeId,
    i: int,
    fl: Seq<(bool, int, int)>,
) -> (r: (int, Seq<(bool, int, int)>, int))
    requires
        grun_start(c0),
        gstate(c0, top, i, fl, 1),
        popped(top, mid, Task::Node(id)),
        c0.ir.nodes@[id.spec_index() as int].kind is Group,
        gopt_task(mid.tasks@),
        super::gentered(mid, c, id),
        c.ir == mid.ir,
    ensures
        gstate(c0, c, r.0, r.1, r.2),
{
    let ir = c0.ir;
    let n = ir.nodes@;
    let es = ges(ir);
    let f = gcode(es, es.len() as int);
    let ex = top.exits@;
    let eb = ex.len() as int;
    let k = id.spec_index() as int;
    let lo = fl.last().1;
    let cls = fl.last().2;
    let tk = Task::Node(id);
    assert(top.tasks@.last() == tk);
    assert(top.tasks@.drop_last() =~= mid.tasks@);
    let rfl = fl.drop_last();
    lemma_igw_class(n, k, lo, cls);
    let ch = n[k].kind->Group_0;
    let b = cigt(n, k - 1, 2);
    let g = cigt(n, k, cls);
    assert(g == seq![GTok::Open(false)] + b + seq![GTok::Close(false)]);
    assert(g.drop_last() =~= seq![GTok::Open(false)] + b);
    lemma_at_split(es, i, seq![GTok::Open(false)], b);
    lemma_at_one(es, i, GTok::Open(false));
    let e1 = i + 1 + b.len();
    assert(es[e1] == GTok::Close(true));
    // The group's `)?` closes its `(`, which does not capture.
    lemma_cskip_tree(n, es, k - 1, 2, i + 1);
    assert(gcl(es, i + 1, 0) == gcl(es, e1, 0));
    assert(gclose(es, i) == e1);
    assert(gopt(es, i));
    lemma_gop_close(es, i);
    assert(!gcap(es, e1));
    lemma_gcover_bounds(ir, es, f, ex, top.tasks@, fl, i, eb, true);
    let alt = n[k - 1].kind is Alternation;
    if !alt {
        assert(tdepth(n, k - 1, 2) == 0);
        assert(gnext(es, i + 1, 0) == gnext(es, e1, 0));
        assert(!galt(es, i));
    }
    assert(igcaps(n, k, cls) == igcaps(n, k - 1, 2));
    assert(gnr(es, i + 1) == gnr(es, i));
    assert(gnr(es, e1 + 1) == gnr(es, e1));
    assert(caps_at(es, igcaps(n, k - 1, 2), i + 1, e1));
    let s1 = mid.tasks@.push(Task::GroupExit);
    assert(c.tasks@ == s1.push(Task::Node(ch)));
    let fl1 = rfl.push((false, 0int, 0int));
    let j = if alt { i } else { i + 1 };
    let h2: int = if alt { 1 } else { 0 };
    let fl2 = fl1.push((alt, lo, 2int));
    assert(s1.drop_last() =~= mid.tasks@);
    assert(c.tasks@.drop_last() =~= s1);
    assert(fl1.drop_last() =~= rfl);
    assert(fl2.drop_last() =~= fl1);
    assert(ch.spec_index() == k - 1);
    assert(gcover(ir, es, f, ex, s1, fl1, e1, eb, false));
    assert(gcover(ir, es, f, ex, c.tasks@, fl2, j, eb, true));
    lemma_gcode_len(es, i);
    lemma_ecode_len(es, i);
    assert(cpos(es, j) + h2 == cpos(es, i) + 1);
    assert forall|q: int| 0 <= q < cpos(es, i) + 1 implies (#[trigger] c.prog.insts@[q] == top.prog.insts@[q] && (pend(
        top.tasks@,
        top.exits@,
        q,
    ) ==> pend(c.tasks@, c.exits@, q))) || c.prog.insts@[q] == f[q] by {
        lemma_psplit_push(mid.tasks@, tk, q);
        lemma_psplit_push(mid.tasks@, Task::GroupExit, q);
        lemma_psplit_push(s1, Task::Node(ch), q);
    }
    lemma_agree(top.prog.insts@, c.prog.insts@, f, cpos(es, i) + 1, cpos(es, i) + 1, top.tasks@, top.exits@, c.tasks@, c.exits@);
    lemma_ngx_push(mid.tasks@, tk);
    lemma_ngx_push(mid.tasks@, Task::GroupExit);
    lemma_ngx_push(s1, Task::Node(ch));
    if !alt {
        assert(glits(es, i + 1) =~= glits(es, i));
        assert(gcls(es, i + 1) =~= gcls(es, i));
    }
    (j, fl2, h2)
}

/// A `Node` task of an optional capturing group ([`gopt_task`]), the
/// `Split` past it emitted, moves [`gstate`] on into its body: the `(`'s
/// `RegSavePos` in the next register, then, for a body of alternatives,
/// the `(`'s `Split` still to come (`h`); the body's task, and the
/// group's `CaptureEnd` and exit ([`super::gentered`]).
#[verifier::spinoff_prover]
pub(crate) proof fn lemma_g_ocap<U: CodeUnit>(
    c0: Compiler<'_, U>,
    top: Compiler<'_, U>,
    mid: Compiler<'_, U>,
    c: Compiler<'_, U>,
    id: NodeId,
    i: int,
    fl: Seq<(bool, int, int)>,
) -> (r: (int, Seq<(bool, int, int)>, int))
    requires
        grun_start(c0),
        gstate(c0, top, i, fl, 1),
        popped(top, mid, Task::Node(id)),
        c0.ir.nodes@[id.spec_index() as int].kind is Capture,
        gopt_task(mid.tasks@),
        super::gentered(mid, c, id),
        c.ir == mid.ir,
    ensures
        gstate(c0, c, r.0, r.1, r.2),
{
    let ir = c0.ir;
    let n = ir.nodes@;
    let es = ges(ir);
    let f = gcode(es, es.len() as int);
    let ex = top.exits@;
    let eb = ex.len() as int;
    let k = id.spec_index() as int;
    let lo = fl.last().1;
    let cls = fl.last().2;
    let tk = Task::Node(id);
    assert(top.tasks@.last() == tk);
    assert(top.tasks@.drop_last() =~= mid.tasks@);
    let rfl = fl.drop_last();
    lemma_ocap_facts(c0, top, mid, id, i, fl);
    let group = n[k].kind->Capture_group;
    let ch = n[k].kind->Capture_child;
    let b = cigt(n, k - 1, 2);
    let e1 = i + 1 + b.len();
    let reg = mid.prog.regs;
    let pc = cpos(es, i);
    let alt = n[k - 1].kind is Alternation;
    let ce = Task::CaptureEnd { group, reg, start: (pc + 1) as u32 };
    let s1 = mid.tasks@.push(Task::GroupExit);
    let s2 = s1.push(ce);
    assert(c.tasks@ == s2.push(Task::Node(ch)));
    let fl1 = rfl.push((false, 0int, 0int));
    let fl2 = fl1.push((false, 0int, 0int));
    let j = if alt { i } else { i + 1 };
    let h2: int = if alt { 2 } else { 0 };
    let fl3 = fl2.push((alt, lo, 2int));
    assert(s1.drop_last() =~= mid.tasks@);
    assert(s2.drop_last() =~= s1);
    assert(c.tasks@.drop_last() =~= s2);
    assert(fl1.drop_last() =~= rfl);
    assert(fl2.drop_last() =~= fl1);
    assert(fl3.drop_last() =~= fl2);
    assert(ch.spec_index() == k - 1);
    assert(gcover(ir, es, f, ex, s1, fl1, e1, eb, true));
    assert(gcover(ir, es, f, ex, s2, fl2, e1, eb, false));
    assert(gcover(ir, es, f, ex, c.tasks@, fl3, j, eb, true));
    assert(c.prog.insts@ == top.prog.insts@.push(Inst::RegSavePos { reg }));
    assert forall|q: int| 0 <= q < pc + 1 implies (#[trigger] c.prog.insts@[q] == top.prog.insts@[q] && (pend(
        top.tasks@,
        top.exits@,
        q,
    ) ==> pend(c.tasks@, c.exits@, q))) || c.prog.insts@[q] == f[q] by {
        lemma_psplit_push(mid.tasks@, tk, q);
        lemma_psplit_push(mid.tasks@, Task::GroupExit, q);
        lemma_psplit_push(s1, ce, q);
        lemma_psplit_push(s2, Task::Node(ch), q);
    }
    assert(cpos(es, j) + h2 == pc + 2);
    lemma_agree(top.prog.insts@, c.prog.insts@, f, pc + 1, pc + 2, top.tasks@, top.exits@, c.tasks@, c.exits@);
    lemma_ngx_push(mid.tasks@, tk);
    lemma_ngx_push(mid.tasks@, Task::GroupExit);
    lemma_ngx_push(s1, ce);
    lemma_ngx_push(s2, Task::Node(ch));
    (j, fl3, h2)
}

/// What a popped `Node` task of an optional capturing group (node `k`,
/// of body `k - 1`, [`gopt_task`]) reads: its elements but the `)?` from
/// `i`, the `)?` closing the `(`, which captures, is optional, is
/// numbered one more than the capturing `(`s before it, and compiles to
/// the `Split` past the group, emitted, then the `RegSavePos` of the next
/// register.
#[verifier::spinoff_prover]
pub(crate) proof fn lemma_ocap_facts<U: CodeUnit>(
    c0: Compiler<'_, U>,
    top: Compiler<'_, U>,
    mid: Compiler<'_, U>,
    id: NodeId,
    i: int,
    fl: Seq<(bool, int, int)>,
)
    requires
        grun_start(c0),
        gstate(c0, top, i, fl, 1),
        popped(top, mid, Task::Node(id)),
        c0.ir.nodes@[id.spec_index() as int].kind is Capture,
        gopt_task(mid.tasks@),
    ensures
        ({
            let ir = c0.ir;
            let n = ir.nodes@;
            let es = ges(ir);
            let f = gcode(es, es.len() as int);
            let k = id.spec_index() as int;
            let b = cigt(n, k - 1, 2);
            let e1 = i + 1 + b.len();
            let group = n[k].kind->Capture_group;
            let alt = n[k - 1].kind is Alternation;
            &&& fl.len() == top.tasks@.len()
            &&& !fl.last().0
            &&& n[k].kind->Capture_child.spec_index() == k - 1
            &&& cigw(n, k - 1, fl.last().1, 2)
            &&& at(es, i + 1, b)
            &&& 0 <= i && e1 < es.len() && es[i] == GTok::Open(true) && es[e1] == GTok::Close(true)
            &&& gcap(es, e1) && gop(es, e1) == i && gopt(es, i) && gclose(es, i) == e1
            &&& caps_at(es, igcaps(n, k - 1, 2), i + 1, e1)
            &&& group as int == gnr(es, i) + 1 && gnr(es, i + 1) == gnr(es, i) + 1 && gnr(es, e1 + 1) == gnr(es, e1)
            &&& mid.prog.regs as int == gnr(es, i)
            &&& f[cpos(es, i) + 1] == Inst::RegSavePos { reg: mid.prog.regs }
            &&& mid.prog.insts@.len() == cpos(es, i) + 1
            &&& es.len() < 0xaaa3
            &&& !alt ==> cpos(es, i + 1) == cpos(es, i) + 2 && glits(es, i + 1) == glits(es, i) && gcls(es, i + 1) == gcls(es, i)
            &&& gcover(ir, es, f, top.exits@, mid.tasks@, fl.drop_last(), e1 + 1, top.exits@.len() as int, false)
        }),
{
    let ir = c0.ir;
    let n = ir.nodes@;
    let es = ges(ir);
    let f = gcode(es, es.len() as int);
    let ex = top.exits@;
    let eb = ex.len() as int;
    let k = id.spec_index() as int;
    let lo = fl.last().1;
    let cls = fl.last().2;
    assert(top.tasks@.last() == Task::Node(id));
    assert(top.tasks@.drop_last() =~= mid.tasks@);
    lemma_igw_class(n, k, lo, cls);
    let group = n[k].kind->Capture_group;
    let b = cigt(n, k - 1, 2);
    let g = cigt(n, k, cls);
    assert(g == seq![GTok::Open(true)] + b + seq![GTok::Close(false)]);
    assert(g.drop_last() =~= seq![GTok::Open(true)] + b);
    lemma_at_split(es, i, seq![GTok::Open(true)], b);
    lemma_at_one(es, i, GTok::Open(true));
    let e1 = i + 1 + b.len();
    assert(es[e1] == GTok::Close(true));
    lemma_gcover_bounds(ir, es, f, ex, top.tasks@, fl, i, eb, true);
    // The group's `)?` closes its `(`, which captures and is optional.
    lemma_cskip_tree(n, es, k - 1, 2, i + 1);
    assert(gcl(es, i + 1, 0) == gcl(es, e1, 0));
    assert(gclose(es, i) == e1);
    assert(gopt(es, i));
    lemma_gop_close(es, i);
    assert(gcap(es, e1));
    assert(igcaps(n, k, cls) == seq![group] + igcaps(n, k - 1, 2));
    lemma_caps_first(es, group, igcaps(n, k - 1, 2), i, e1 + 1);
    assert(gnr(es, e1 + 1) == gnr(es, e1));
    assert(caps_at(es, igcaps(n, k - 1, 2), i + 1, e1));
    // The `(`'s code: the `Split` past it, emitted, its `RegSavePos`,
    // then a `Split` if its body has alternatives.
    let pc = cpos(es, i);
    lemma_gcode_prefix(es, i, es.len() as int);
    lemma_gcode_len(es, es.len() as int);
    lemma_gcode_len(es, i);
    lemma_ecode_len(es, i);
    assert(f[pc + 1] == ecode(es, i)[1]);
    assert(ecode(es, i)[1] == Inst::RegSavePos { reg: gnr(es, i) as u32 });
    lemma_gnr_mono(es, 0, i);
    assert(es.len() < 0xaaa3);
    let alt = n[k - 1].kind is Alternation;
    if !alt {
        assert(tdepth(n, k - 1, 2) == 0);
        assert(gnext(es, i + 1, 0) == gnext(es, e1, 0));
        assert(!galt(es, i));
        assert(glits(es, i + 1) =~= glits(es, i));
        assert(gcls(es, i + 1) =~= gcls(es, i));
    }
}

/// A `LoopEnd` task meets no error: its `Split`, at an optional group's
/// `(`, is in the code, and there is room.
pub(crate) proof fn lemma_g_pre_loop<U: CodeUnit>(
    c0: Compiler<'_, U>,
    top: Compiler<'_, U>,
    mid: Compiler<'_, U>,
    l: super::Loop,
    i: int,
    fl: Seq<(bool, int, int)>,
)
    requires
        grun_start(c0),
        gstate(c0, top, i, fl, 0),
        popped(top, mid, Task::LoopEnd(l)),
    ensures
        l matches super::Loop::Optional { split, greedy } && greedy && split < mid.prog.insts@.len() && mid.prog.insts@.len()
            < subset::CODE_MAX,
{
    let ir = c0.ir;
    let es = ges(ir);
    let f = gcode(es, es.len() as int);
    assert(top.tasks@.last() == Task::LoopEnd(l));
    lemma_gcover_bounds(ir, es, f, top.exits@, top.tasks@, fl, i, top.exits@.len() as int, true);
    let q = gop(es, i - 1);
    assert(gopt(es, q));
    lemma_ecode_len(es, q);
    lemma_gcode_prefix(es, q + 1, i);
    lemma_gcode_len(es, i);
}

/// A `LoopEnd` task moves [`gstate`] on just after its optional group's
/// `)?`: the `Split` at the group's `(` patched, on into the group or on
/// to here ([`super::opt_ended`]).
#[verifier::spinoff_prover]
pub(crate) proof fn lemma_g_loopend<U: CodeUnit>(
    c0: Compiler<'_, U>,
    top: Compiler<'_, U>,
    mid: Compiler<'_, U>,
    c: Compiler<'_, U>,
    split: u32,
    greedy: bool,
    i: int,
    fl: Seq<(bool, int, int)>,
)
    requires
        grun_start(c0),
        gstate(c0, top, i, fl, 0),
        popped(top, mid, Task::LoopEnd(super::Loop::Optional { split, greedy })),
        super::opt_ended(mid, c, split, greedy),
        c.ir == mid.ir,
    ensures
        gstate(c0, c, i, fl.drop_last(), 0),
{
    let ir = c0.ir;
    let es = ges(ir);
    let f = gcode(es, es.len() as int);
    let t = Task::LoopEnd(super::Loop::Optional { split, greedy });
    assert(top.tasks@.last() == t);
    assert(top.tasks@.drop_last() =~= mid.tasks@);
    lemma_g_pre_loop(c0, top, mid, super::Loop::Optional { split, greedy }, i, fl);
    lemma_gcover_bounds(ir, es, f, top.exits@, top.tasks@, fl, i, top.exits@.len() as int, true);
    let q = gop(es, i - 1);
    let at = split as int;
    // The optional `(`'s code opens with the `Split` past its group, to
    // just after its `)?`, here.
    assert(gopt(es, q));
    lemma_gcode_prefix(es, q, es.len() as int);
    lemma_gcode_len(es, es.len() as int);
    lemma_gcode_len(es, i);
    lemma_ecode_len(es, q);
    assert(f[cpos(es, q) + 0] == ecode(es, q)[0]);
    assert(f[at] == opt_split(es, q));
    assert(c.prog.insts@[at] == f[at]);
    assert forall|k: int| 0 <= k < cpos(es, i) implies (#[trigger] c.prog.insts@[k] == top.prog.insts@[k] && (pend(
        top.tasks@,
        top.exits@,
        k,
    ) ==> pend(c.tasks@, c.exits@, k))) || c.prog.insts@[k] == f[k] by {
        lemma_psplit_push(mid.tasks@, t, k);
    }
    lemma_agree(top.prog.insts@, c.prog.insts@, f, cpos(es, i), cpos(es, i), top.tasks@, top.exits@, c.tasks@, c.exits@);
    lemma_ngx_push(mid.tasks@, t);
    assert(subset::class_values(&c.prog) =~= subset::class_values(&top.prog));
    assert(subset::lit_values(&c.prog) =~= subset::lit_values(&top.prog));
    lemma_gcover_top(ir, es, f, c.exits@, c.tasks@, fl.drop_last(), i, c.exits@.len() as int);
}

/// The task [`run`](Compiler::run) pops in a [`gstate`] meets no error
/// but for want of memory: each kind as [`Compiler::task`] says.
#[verifier::spinoff_prover]
pub(crate) proof fn lemma_g_pre<U: CodeUnit>(
    c0: Compiler<'_, U>,
    top: Compiler<'_, U>,
    mid: Compiler<'_, U>,
    task: Task,
    i: int,
    fl: Seq<(bool, int, int)>,
    h: int,
)
    requires
        grun_start(c0),
        gstate(c0, top, i, fl, h),
        popped(top, mid, task),
    ensures
        task is Node || task is LiteralRun || task is AltNext || task is AltEnd || task is GroupExit || task is CaptureEnd
            || task is LoopEnd,
        h >= 1 ==> task is Node || task is GroupExit,
        task matches Task::Node(id) ==> {
            &&& id.spec_index() < mid.ir.nodes@.len()
            &&& (!(mid.ir.nodes@[id.spec_index() as int].kind is Concat) && !(mid.ir.nodes@[id.spec_index() as int].kind is Alternation)
                && !(mid.ir.nodes@[id.spec_index() as int].kind is Group) && !(mid.ir.nodes@[id.spec_index() as int].kind is Capture)
                && !(mid.ir.nodes@[id.spec_index() as int].kind is Assertion)
                && !cg_pcre2_syntax::subset::igopt_at(mid.ir.nodes@, id.spec_index() as int) ==> super::run_node(mid.ir, id)
                && mid.prog.insts@.len() + 2 < subset::CODE_MAX && super::item_ok(mid))
            &&& (mid.ir.nodes@[id.spec_index() as int].kind is Concat || mid.ir.nodes@[id.spec_index() as int].kind is Alternation
                || mid.ir.nodes@[id.spec_index() as int].kind is Group || mid.ir.nodes@[id.spec_index() as int].kind is Capture
                || mid.ir.nodes@[id.spec_index() as int].kind is Assertion
                || cg_pcre2_syntax::subset::igopt_at(mid.ir.nodes@, id.spec_index() as int) ==> super::gnode_ready(mid, id))
            &&& (h >= 1 ==> mid.ir.nodes@[id.spec_index() as int].kind is Alternation || ((mid.ir.nodes@[id.spec_index() as int].kind is Group
                || mid.ir.nodes@[id.spec_index() as int].kind is Capture)
                && gopt_task(mid.tasks@)))
            &&& (gopt_task(mid.tasks@) ==> h == 1)
        },
        task matches Task::LoopEnd(l) ==> l matches super::Loop::Optional { split, greedy } && greedy && split
            < mid.prog.insts@.len() && mid.prog.insts@.len() < subset::CODE_MAX,
        task matches Task::LiteralRun { node, start, end } ==> subset::lit_task(mid.ir, node, start, end)
            && mid.prog.insts@.len() + 2 < subset::CODE_MAX && mid.prog.literals@.len() < subset::SEQ_MAX,
        task matches Task::AltNext { node, index, split, base } ==> super::alt_ready(mid, node, index, split),
        task matches Task::AltEnd { base, then } ==> !then && super::end_ready(mid, base),
        task is GroupExit ==> mid.depth > 0,
        task is CaptureEnd ==> super::cend_ready(mid),
{
    let ir = c0.ir;
    let es = ges(ir);
    let f = gcode(es, es.len() as int);
    assert(top.tasks@.last() == task);
    assert(top.tasks@.drop_last() =~= mid.tasks@);
    lemma_gcover_bounds(ir, es, f, top.exits@, top.tasks@, fl, i, top.exits@.len() as int, true);
    match task {
        Task::Node(id) => lemma_g_pre_node(c0, top, mid, id, i, fl, h),
        Task::LiteralRun { node, start, end } => {
            lemma_gcode_len(es, i);
            if i >= 1 {
                lemma_gtables_bound(es, i);
            }
            lemma_gtables_len(es, i);
            assert(subset::lit_values(&top.prog).len() == top.prog.literals@.len());
        },
        Task::AltNext { node, index, split, base } => lemma_g_pre_next(c0, top, mid, node, index, split, base, i, fl),
        Task::AltEnd { base, then } => lemma_g_pre_end(c0, top, mid, base, then, i, fl),
        Task::GroupExit => lemma_ngx_push(mid.tasks@, task),
        Task::CaptureEnd { .. } => lemma_g_pre_cend(c0, top, mid, task, i, fl),
        Task::LoopEnd(l) => lemma_g_pre_loop(c0, top, mid, l, i, fl),
        _ => {},
    }
}

/// One task of [`run`](Compiler::run) keeps [`gstate`]: `top` before
/// it pops `task`, at element `i` and `h` instructions into its code,
/// `mid` after the pop, `c` after the task, as [`Compiler::task`] says.
pub(crate) proof fn lemma_g_step<U: CodeUnit>(
    c0: Compiler<'_, U>,
    top: Compiler<'_, U>,
    mid: Compiler<'_, U>,
    c: Compiler<'_, U>,
    task: Task,
    i: int,
    fl: Seq<(bool, int, int)>,
    h: int,
) -> (r: (int, Seq<(bool, int, int)>, int))
    requires
        grun_start(c0),
        gstate(c0, top, i, fl, h),
        popped(top, mid, task),
        c.ir == mid.ir,
        task matches Task::Node(id) ==> super::entered_run(mid, c, id) && super::gentered(mid, c, id),
        task matches Task::LiteralRun { node, start, end } ==> super::ran_literal(mid, c, node, start, end),
        task matches Task::AltNext { node, index, split, base } ==> super::alt_nexted(mid, c, node, index, split, base),
        task matches Task::AltEnd { base, then } ==> super::alt_ended(mid, c, base),
        task is GroupExit ==> c == (Compiler { depth: (mid.depth - 1) as u32, ..mid }),
        task matches Task::CaptureEnd { group, reg, .. } ==> super::cended(mid, c, group, reg),
        task matches Task::LoopEnd(super::Loop::Optional { split, greedy }) ==> super::opt_ended(mid, c, split, greedy),
    ensures
        gstate(c0, c, r.0, r.1, r.2),
{
    lemma_g_pre(c0, top, mid, task, i, fl, h);
    match task {
        Task::Node(id) => {
            let kind = c0.ir.nodes@[id.spec_index() as int].kind;
            if kind is Concat {
                let r = lemma_g_concat(c0, top, mid, c, id, i, fl);
                (r.0, r.1, 0)
            } else if kind is Alternation {
                let r = lemma_g_alt(c0, top, mid, c, id, i, fl, h);
                (r.0, r.1, 0)
            } else if kind is Group && gopt_task(mid.tasks@) {
                lemma_g_ogroup(c0, top, mid, c, id, i, fl)
            } else if kind is Capture && gopt_task(mid.tasks@) {
                lemma_g_ocap(c0, top, mid, c, id, i, fl)
            } else if kind is Group {
                let r = lemma_g_group(c0, top, mid, c, id, i, fl);
                (r.0, r.1, 0)
            } else if kind is Capture {
                lemma_g_cap(c0, top, mid, c, id, i, fl)
            } else if kind is Assertion {
                (lemma_g_anc(c0, top, mid, c, id, i, fl), fl.drop_last(), 0)
            } else if cg_pcre2_syntax::subset::igopt_at(c0.ir.nodes@, id.spec_index() as int) {
                let r = lemma_g_orep(c0, top, mid, c, id, i, fl);
                (r.0, r.1, 1)
            } else {
                (lemma_g_item(c0, top, mid, c, id, i, fl), fl.drop_last(), 0)
            }
        },
        Task::LiteralRun { node, start, end } => (lemma_g_lit(c0, top, mid, c, node, start, end, i, fl), fl.drop_last(), 0),
        Task::AltNext { node, index, split, base } => {
            let r = lemma_g_altnext(c0, top, mid, c, node, index, split, base, i, fl);
            (r.0, r.1, 0)
        },
        Task::AltEnd { base, then } => {
            lemma_g_altend(c0, top, mid, c, base, i, fl);
            (i, fl.drop_last(), 0)
        },
        Task::GroupExit => (lemma_g_gexit(c0, top, mid, c, i, fl, h), fl.drop_last(), 0),
        Task::CaptureEnd { group, reg, start } => {
            lemma_g_cend(c0, top, mid, c, group, reg, start, i, fl);
            (i, fl.drop_last(), 1)
        },
        Task::LoopEnd(super::Loop::Optional { split, greedy }) => {
            lemma_g_loopend(c0, top, mid, c, split, greedy, i, fl);
            (i, fl.drop_last(), 0)
        },
        _ => (i, fl, h),
    }
}

} // verus!
