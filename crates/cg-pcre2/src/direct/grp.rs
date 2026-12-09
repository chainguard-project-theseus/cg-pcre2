//! The grouped direct emit, design A (verus/theorems/DE1.md, item 22): a
//! pattern of alternatives and groups compiled straight to `gprog`, the
//! IR path's program, reading the pattern once. Each element's code is
//! emitted where the element is read; a group's `Split`s, which the code
//! has before code emitted first, are put in when the `|` or `)?` that
//! decides them is read, and the code after the insertion point moves one
//! place with every target past it ([`insert`]). `direct::grp_layout`
//! proves the code after each element is the completion's.

use super::grp_common::{Budget, El, Fold, Gate, LeadRun, Read, grep_mode, read_el};
#[cfg(verus_keep_ghost)]
use super::grp_layout::{
    bt, bump, comp, hole, hole_t, ins, lay_inv, lemma_bar_code, lemma_bar_cpos, lemma_bar_slot,
    lemma_comp, lemma_counts_prefix, lemma_fill_start, lemma_frames_order, lemma_inv_bar,
    lemma_inv_bar_at, lemma_inv_close, lemma_inv_open, lemma_inv_piece, lemma_lay_bounds,
    lemma_run_chars_more, lemma_run_code, lemma_run_tables, lemma_scan_step, lemma_tables_prefix,
    lemma_tr_code, lemma_tr_cpos, lemma_wcode_gcode, lemma_wcode_len, lemma_wcode_prefix, reloc,
    small, tr_at, wcode,
};
#[cfg(verus_keep_ghost)]
use crate::compile::gseq::{
    cpos, gclose, gcls, glits, gnc, gnl, gnr, lemma_gtables_len, nxt, pchar, run_chars,
};
#[cfg(verus_keep_ghost)]
use crate::compile::subset::{class_sets, plain_class, unit_values, values_of};
use crate::compile::try_push;
use crate::vm::{Class, CodeUnit, Inst};
use cg_pcre2_syntax::parse::opt;
use cg_pcre2_syntax::subset::GTok;
#[cfg(verus_keep_ghost)]
use cg_pcre2_syntax::subset::{Tok, tok_char};
use vstd::prelude::*;

verus! {

/// An `|`'s `Jump` target until its group's `)` is read
/// ([`hole_t`]).
pub(super) const HOLE: u32 = u32::MAX;

/// A target, an instruction put in at `s` ([`bt`]).
fn bt_exec(t: u32, s: usize) -> (r: u32)
    ensures
        r == bt(t, s as int),
{
    if t as usize > s && t != HOLE {
        t + 1
    } else {
        t
    }
}

/// An instruction's targets, an instruction put in at `s` ([`bump`]).
fn bump_exec(x: Inst, s: usize) -> (r: Inst)
    ensures
        r == bump(x, s as int),
{
    match x {
        Inst::Split { first, second } => Inst::Split { first: bt_exec(first, s), second: bt_exec(second, s) },
        Inst::Jump(t) => Inst::Jump(bt_exec(t, s)),
        _ => x,
    }
}

/// `x` put in at `s`, the code after it moved one place and every target
/// in it past `s` one on ([`ins`]). The code before `s` has no target
/// past it, so it stays as it is.
pub(super) fn insert(insts: &mut Vec<Inst>, s: usize, x: Inst)
    requires
        s <= old(insts)@.len() < 0x4000_0000,
        reloc(old(insts)@.subrange(0, s as int), s as int) == old(insts)@.subrange(0, s as int),
    ensures
        final(insts)@ == ins(old(insts)@, s as int, x),
{
    let ghost c = insts@;
    insts.insert(s, x);
    let mut y = s + 1;
    while y < insts.len()
        invariant
            s < y <= insts@.len(),
            insts@.len() == c.len() + 1,
            insts@.subrange(0, s as int) == c.subrange(0, s as int),
            insts@[s as int] == x,
            forall|z: int| s < z < y ==> #[trigger] insts@[z] == bump(c[z - 1], s as int),
            forall|z: int| y <= z < insts@.len() ==> #[trigger] insts@[z] == c[z - 1],
        decreases insts@.len() - y,
    {
        let v = bump_exec(insts[y], s);
        insts.set(y, v);
        y += 1;
    }
    proof {
        let r = ins(c, s as int, x);
        assert(r.len() == insts@.len());
        assert forall|z: int| 0 <= z < r.len() implies #[trigger] insts@[z] == r[z] by {
            if z < s {
                assert(reloc(c.subrange(0, s as int), s as int)[z] == c.subrange(0, s as int)[z]);
                assert(insts@[z] == insts@.subrange(0, s as int)[z]);
            }
        }
        assert(insts@ =~= r);
    }
}

// ---- The code so far ----

/// An open group: where its code starts, whether it captures and in which
/// register, whether it has had an `|` and where the last one's `Jump`
/// is, and where its holes start among the holes.
pub(super) struct Frame {
    pub(super) open: usize,
    pub(super) cap: bool,
    pub(super) reg: u32,
    pub(super) bar: bool,
    pub(super) last_jump: usize,
    pub(super) holes: usize,
}

/// The code so far, its literal and class tables, the open groups, the
/// holes' positions, the capturing groups opened, and the run of literal
/// characters not yet emitted: how many, the first one's character and
/// code unit, and the units of a run of two or more.
pub(super) struct Code<U> {
    pub(super) insts: Vec<Inst>,
    pub(super) literals: Vec<Vec<U>>,
    pub(super) classes: Vec<Class>,
    pub(super) frames: Vec<Frame>,
    pub(super) holes: Vec<usize>,
    pub(super) caps: u32,
    pub(super) run: usize,
    pub(super) run_ch: u32,
    pub(super) run_first: Option<U>,
    pub(super) run_units: Vec<U>,
}

/// Where each open group's holes start.
pub(super) open spec fn fhs(fs: Seq<Frame>) -> Seq<int> {
    Seq::new(fs.len(), |x: int| fs[x].holes as int)
}

/// The open group whose `(` is element `o` of the completion `a` and
/// whose last separator is `l`, as `f` records it.
pub(super) open spec fn frame_at(f: Frame, a: Seq<GTok>, o: int, l: int) -> bool {
    &&& f.open as int == cpos(a, o)
    &&& f.cap == (a[o] == GTok::Open(true))
    &&& f.reg as int == gnr(a, o)
    &&& f.bar == (l != o)
    &&& f.bar ==> f.last_jump as int == cpos(a, l)
}

/// `cd` after the elements of `es` before `k`, its open groups `os`, `ls`
/// (`lay_inv`), holes `hb`, and its run of literal characters from `rs`:
/// the code of the completion's elements before `rs` (`wcode`), their
/// tables, and the run's characters held back, the whole run.
pub(super) open spec fn code_at<U: CodeUnit>(
    cd: Code<U>,
    es: Seq<GTok>,
    k: int,
    os: Seq<int>,
    ls: Seq<int>,
    hb: Seq<int>,
    rs: int,
) -> bool {
    code_w(cd, es, k, os, ls, hb, rs) && !pchar(es, rs - 1)
}

/// [`code_at`], but the run held back may follow characters emitted
/// already: just after the run is emitted, before the element that ends
/// it is read.
pub(super) open spec fn code_w<U: CodeUnit>(
    cd: Code<U>,
    es: Seq<GTok>,
    k: int,
    os: Seq<int>,
    ls: Seq<int>,
    hb: Seq<int>,
    rs: int,
) -> bool {
    let d = cd.frames@.len();
    let a = comp(es, k, d);
    &&& lay_inv(es, k, os, ls, hb, fhs(cd.frames@))
    &&& os.len() == d
    &&& 1 <= rs <= k
    &&& forall|i: int| rs <= i < k ==> #[trigger] pchar(es, i)
    &&& cd.insts@ == wcode(a, k, rs)
    &&& values_of(cd.literals@) == glits(a, rs)
    &&& class_sets(cd.classes@) == gcls(a, rs)
    &&& forall|j: int| 0 <= j < cd.classes@.len() ==> plain_class(#[trigger] cd.classes@[j])
    &&& cd.caps as int == gnr(a, k)
    &&& forall|x: int| 0 <= x < d ==> frame_at(#[trigger] cd.frames@[x], a, os[x], ls[x])
    &&& cd.holes@.len() == hb.len()
    &&& forall|h: int| 0 <= h < hb.len() ==> #[trigger] cd.holes@[h] as int == cpos(a, hb[h])
    &&& cd.run as int == k - rs
    &&& cd.run >= 1 ==> cd.run_ch == tok_char(es[rs]->P_0) && (cd.run_first matches Some(u) && u.spec_value() == cd.run_ch)
    &&& cd.run >= 2 ==> unit_values(cd.run_units@) == run_chars(a, rs)
}

/// The open groups and holes after an element read at `k` that leaves
/// every position up to `k` and every element before it as they were.
proof fn lemma_frames_same(fs: Seq<Frame>, a: Seq<GTok>, b: Seq<GTok>, k: int, os: Seq<int>, ls: Seq<int>)
    requires
        os.len() == fs.len(),
        ls.len() == fs.len(),
        k <= a.len(),
        k <= b.len(),
        forall|i: int| 0 <= i < k ==> #[trigger] a[i] == b[i],
        forall|x: int| 0 <= x <= k ==> #[trigger] cpos(b, x) == cpos(a, x),
        forall|x: int| 0 <= x < fs.len() ==> 0 <= #[trigger] os[x] <= ls[x] < k,
        forall|x: int| 0 <= x < fs.len() ==> frame_at(#[trigger] fs[x], a, os[x], ls[x]),
    ensures
        forall|x: int| 0 <= x < fs.len() ==> frame_at(#[trigger] fs[x], b, os[x], ls[x]),
{
    assert forall|x: int| 0 <= x < fs.len() implies frame_at(#[trigger] fs[x], b, os[x], ls[x]) by {
        let o = os[x];
        assert(a[o] == b[o]);
        lemma_counts_prefix(a, b, o);
        assert(cpos(b, o) == cpos(a, o));
        assert(cpos(b, ls[x]) == cpos(a, ls[x]));
    }
}

/// The run of literal characters, emitted: one character's `Char`, a
/// longer run's `Literal`, the literal table's next entry. After it the
/// code is the completion's before `k`.
// The literal table holds fewer entries than the pattern has units, below
// `SEQ_MAX`, so `as u32` keeps an index's value.
#[allow(clippy::cast_possible_truncation)]
pub(super) fn flush<U: CodeUnit>(
    cd: &mut Code<U>,
    Ghost(es): Ghost<Seq<GTok>>,
    Ghost(k): Ghost<int>,
    Ghost(os): Ghost<Seq<int>>,
    Ghost(ls): Ghost<Seq<int>>,
    Ghost(hb): Ghost<Seq<int>>,
    Ghost(rs): Ghost<int>,
) -> (r: bool)
    requires
        code_at(*old(cd), es, k, os, ls, hb, rs),
        k < es.len(),
    ensures
        r ==> code_w(*final(cd), es, k, os, ls, hb, k),
        final(cd).frames@ == old(cd).frames@,
        final(cd).holes@ == old(cd).holes@,
        final(cd).caps == old(cd).caps,
{
    let ghost d = cd.frames@.len();
    let ghost a = comp(es, k, d);
    proof {
        lemma_comp(es, k, d);
        assert forall|i: int| rs <= i < k implies #[trigger] pchar(a, i) by {
            assert(pchar(es, i));
        }
        if rs > 0 {
            assert(!pchar(es, rs - 1));
        }
        lemma_run_code(a, k, rs, k);
        lemma_run_tables(a, rs, k);
        lemma_gtables_len(a, rs);
    }
    if cd.run == 1 {
        proof {
            assert(cd.run_ch == tok_char(a[rs]->P_0));
        }
        if try_push(&mut cd.insts, Inst::Char(cd.run_ch)).is_err() {
            return false;
        }
    } else if cd.run >= 2 {
        let idx = cd.literals.len() as u32;
        let mut run = Vec::new();
        core::mem::swap(&mut run, &mut cd.run_units);
        proof {
            assert(values_of(cd.literals@.push(run)) =~= values_of(cd.literals@).push(unit_values(run@)));
        }
        if crate::compile::push_kept(&mut cd.literals, run).is_err() || try_push(&mut cd.insts, Inst::Literal(idx)).is_err() {
            return false;
        }
    }
    cd.run = 0;
    proof {
        assert(cd.insts@ =~= wcode(a, k, k));
        assert forall|i: int| k <= i < k implies #[trigger] pchar(es, i) by {}
    }
    true
}

/// After a piece that is no literal character, an anchor or a `(` read
/// at `k`, the run emitted: the code, the tables and the open groups of
/// the elements before `k` are as they were in the completion after it.
proof fn lemma_tr_same<U: CodeUnit>(
    cd: Code<U>,
    es: Seq<GTok>,
    k: int,
    d2: nat,
    os: Seq<int>,
    ls: Seq<int>,
    hb: Seq<int>,
)
    requires
        code_w(cd, es, k, os, ls, hb, k),
        k < es.len(),
        tr_at(es, k, cd.frames@.len(), d2),
        !pchar(es, k),
    ensures
        ({
            let a = comp(es, k, cd.frames@.len());
            let b = comp(es, k + 1, d2);
            &&& wcode(b, k + 1, k) == cd.insts@
            &&& glits(b, k) == glits(a, k) && gcls(b, k) == gcls(a, k)
            &&& gnr(b, k) == gnr(a, k)
            &&& forall|x: int| 0 <= x <= k ==> #[trigger] cpos(b, x) == cpos(a, x)
            &&& forall|i: int| 0 <= i < k ==> #[trigger] b[i] == a[i]
            &&& b[k] == es[k]
            &&& forall|x: int| 0 <= x < cd.frames@.len() ==> frame_at(#[trigger] cd.frames@[x], b, os[x], ls[x])
            &&& forall|h: int| 0 <= h < hb.len() ==> #[trigger] cd.holes@[h] as int == cpos(b, hb[h])
            &&& wcode(b, k + 1, k).len() == cpos(b, k)
        }),
{
    let d = cd.frames@.len();
    let a = comp(es, k, d);
    let b = comp(es, k + 1, d2);
    lemma_comp(es, k, d);
    lemma_comp(es, k + 1, d2);
    lemma_lay_bounds(es, k, os, ls, hb, fhs(cd.frames@));
    lemma_tr_code(es, k, d, d2, k);
    lemma_tr_cpos(es, k, d, d2);
    assert forall|i: int| 0 <= i < k implies #[trigger] a[i] == b[i] by {}
    assert(!pchar(a, k) && !pchar(b, k));
    lemma_tables_prefix(a, b, k);
    lemma_counts_prefix(a, b, k);
    lemma_frames_same(cd.frames@, a, b, k, os, ls);
    lemma_wcode_len(b, k + 1, k);
    assert forall|h: int| 0 <= h < hb.len() implies #[trigger] cd.holes@[h] as int == cpos(b, hb[h]) by {
        assert(hb[h] < k);
    }
}

/// A piece that is no literal character, read at `k`, the run emitted:
/// its code, its class the class table's next entry.
#[allow(clippy::too_many_arguments)]
pub(super) fn emit_piece<U: CodeUnit>(
    cd: &mut Code<U>,
    pc: &super::Piece,
    mode: crate::vm::RepeatMode,
    caseless: bool,
    dotall: bool,
    Ghost(c): Ghost<u32>,
    Ghost(g): Ghost<cg_pcre2_syntax::ast::Greed>,
    Ghost(es): Ghost<Seq<GTok>>,
    Ghost(k): Ghost<int>,
    Ghost(os): Ghost<Seq<int>>,
    Ghost(ls): Ghost<Seq<int>>,
    Ghost(hb): Ghost<Seq<int>>,
) -> (r: bool)
    requires
        code_w(*old(cd), es, k, os, ls, hb, k),
        k < es.len(),
        k < crate::compile::subset::SEQ_MAX,
        small(k + 1, os.len()),
        es[0] is Open,
        es[k] == GTok::P(super::piece_tok(*pc, c, g)),
        !(super::piece_tok(*pc, c, g) is Char),
        super::item_ok(pc.item, c),
        pc.quant != 0 ==> mode == crate::compile::subset::rep_mode(g),
        caseless == (c & cg_pcre2_syntax::parse::opt::CASELESS != 0),
        dotall == (c & cg_pcre2_syntax::parse::opt::DOTALL != 0),
    ensures
        r ==> code_at(*final(cd), es, k + 1, os, ls, hb, k + 1),
{
    let ghost d = cd.frames@.len();
    let ghost a = comp(es, k, d);
    let ghost b = comp(es, k + 1, d);
    let ghost t = super::piece_tok(*pc, c, g);
    proof {
        lemma_comp(es, k, d);
        lemma_comp(es, k + 1, d);
        assert(tr_at(es, k, d, d));
        assert(!pchar(es, k));
        lemma_tr_same(*cd, es, k, d, os, ls, hb);
        lemma_inv_piece(es, k, os, ls, hb, fhs(cd.frames@));
        lemma_gtables_len(a, k);
        crate::compile::gseq::lemma_gtables_bound(a, k);
        assert(cd.classes@.len() == gnc(a, k));
    }
    if !super::emit_code(pc, mode, caseless, dotall, &mut cd.insts, &mut cd.classes, Ghost(c), Ghost(g)) {
        return false;
    }
    proof {
        lemma_gtables_len(b, k);
        let f = super::grp_layout::facts(b, k);
        super::grp_layout::lemma_ecode_of(b, k);
        assert(!super::grp_layout::hole(b, k + 1, k));
        assert(!pchar(b, k));
        assert(!crate::compile::gseq::lit_start(b, k));
        assert(wcode(b, k + 1, k + 1) == wcode(b, k + 1, k) + super::grp_layout::ecode_h(f, false));
        assert(super::grp_layout::ecode_of(f) == crate::compile::subset::tok_code(t, gnc(b, k)));
        assert(cd.insts@ =~= wcode(b, k + 1, k + 1));
        assert(gcls(b, k + 1) == gcls(b, k) + crate::compile::subset::tok_classes(t));
        assert(glits(b, k + 1) =~= glits(b, k));
        assert(gnr(b, k + 1) == gnr(b, k));
        assert forall|i: int| k + 1 <= i < k + 1 implies #[trigger] pchar(es, i) by {}
    }
    true
}

/// An anchor read at `k`, the run emitted: its `Assert`.
pub(super) fn emit_anchor<U: CodeUnit>(
    cd: &mut Code<U>,
    inst: Inst,
    Ghost(es): Ghost<Seq<GTok>>,
    Ghost(k): Ghost<int>,
    Ghost(os): Ghost<Seq<int>>,
    Ghost(ls): Ghost<Seq<int>>,
    Ghost(hb): Ghost<Seq<int>>,
) -> (r: bool)
    requires
        code_w(*old(cd), es, k, os, ls, hb, k),
        k < es.len(),
        small(k + 1, os.len()),
        es[k] matches GTok::A(an) && inst == Inst::Assert(crate::compile::gseq::vm_anc(an)),
    ensures
        r ==> code_at(*final(cd), es, k + 1, os, ls, hb, k + 1),
{
    let ghost d = cd.frames@.len();
    let ghost a = comp(es, k, d);
    let ghost b = comp(es, k + 1, d);
    proof {
        lemma_comp(es, k, d);
        lemma_comp(es, k + 1, d);
        assert(tr_at(es, k, d, d));
        lemma_tr_same(*cd, es, k, d, os, ls, hb);
        lemma_inv_piece(es, k, os, ls, hb, fhs(cd.frames@));
    }
    if try_push(&mut cd.insts, inst).is_err() {
        return false;
    }
    proof {
        let f = super::grp_layout::facts(b, k);
        super::grp_layout::lemma_ecode_of(b, k);
        assert(!super::grp_layout::hole(b, k + 1, k));
        assert(wcode(b, k + 1, k + 1) == wcode(b, k + 1, k) + super::grp_layout::ecode_h(f, false));
        assert(cd.insts@ =~= wcode(b, k + 1, k + 1));
        assert(gcls(b, k + 1) =~= gcls(b, k));
        assert(glits(b, k + 1) =~= glits(b, k));
        assert(gnr(b, k + 1) == gnr(b, k));
        assert forall|i: int| k + 1 <= i < k + 1 implies #[trigger] pchar(es, i) by {}
    }
    true
}

/// A `(` read at `k`, the run emitted: a capturing group's `RegSavePos`
/// in the register its number less one, and its frame.
pub(super) fn open_group<U: CodeUnit>(
    cd: &mut Code<U>,
    cap: bool,
    Ghost(es): Ghost<Seq<GTok>>,
    Ghost(k): Ghost<int>,
    Ghost(os): Ghost<Seq<int>>,
    Ghost(ls): Ghost<Seq<int>>,
    Ghost(hb): Ghost<Seq<int>>,
) -> (r: bool)
    requires
        code_w(*old(cd), es, k, os, ls, hb, k),
        k < es.len(),
        small(k + 1, os.len() + 1),
        es[k] == GTok::Open(cap),
        old(cd).caps < 0x1000_0000,
    ensures
        r ==> code_at(*final(cd), es, k + 1, os.push(k), ls.push(k), hb, k + 1),
{
    let ghost d = cd.frames@.len();
    let ghost a = comp(es, k, d);
    let ghost b = comp(es, k + 1, d + 1);
    proof {
        lemma_comp(es, k, d);
        lemma_comp(es, k + 1, d + 1);
        assert(tr_at(es, k, d, d + 1));
        lemma_tr_same(*cd, es, k, d + 1, os, ls, hb);
        lemma_inv_open(es, k, os, ls, hb, fhs(cd.frames@));
        lemma_scan_step(b, k + 1, 0);
        lemma_wcode_len(a, k, k);
    }
    let open = cd.insts.len();
    let reg = cd.caps;
    if cap {
        if try_push(&mut cd.insts, Inst::RegSavePos { reg }).is_err() {
            return false;
        }
        cd.caps += 1;
    }
    let f = Frame { open, cap, reg, bar: false, last_jump: 0, holes: cd.holes.len() };
    if try_push(&mut cd.frames, f).is_err() {
        return false;
    }
    proof {
        let fb = super::grp_layout::facts(b, k);
        super::grp_layout::lemma_ecode_of(b, k);
        assert(gclose(b, k) == k + 1 && nxt(b, k) == k + 1);
        assert(!fb.opt && !fb.alt);
        assert(!super::grp_layout::hole(b, k + 1, k));
        assert(wcode(b, k + 1, k + 1) == wcode(b, k + 1, k) + super::grp_layout::ecode_h(fb, false));
        assert(cd.insts@ =~= wcode(b, k + 1, k + 1));
        assert(gcls(b, k + 1) =~= gcls(b, k));
        assert(glits(b, k + 1) =~= glits(b, k));
        assert(fhs(cd.frames@) =~= fhs(old(cd).frames@).push(old(cd).holes@.len() as int));
        assert(frame_at(f, b, k, k));
        assert forall|x: int| 0 <= x < d + 1 implies frame_at(#[trigger] cd.frames@[x], b, os.push(k)[x], ls.push(k)[x]) by {
            if x < d {
                assert(cd.frames@[x] == old(cd).frames@[x]);
            }
        }
        assert forall|i: int| k + 1 <= i < k + 1 implies #[trigger] pchar(es, i) by {}
    }
    true
}

/// An `|` read at `k`, the run emitted: the `Split` of the alternative
/// it ends put in at the end of the innermost open group's last
/// separator's code (its `(`, after a capturing group's `RegSavePos`, or
/// its last `|`'s `Jump`), to that alternative or past the `|`'s own
/// `Jump`, then that `Jump`, a hole.
// Positions are below `SEQ_MAX` (code at most three instructions an
// element), so `as u32` keeps their values.
#[allow(clippy::cast_possible_truncation)]
pub(super) fn bar_step<U: CodeUnit>(
    cd: &mut Code<U>,
    Ghost(es): Ghost<Seq<GTok>>,
    Ghost(k): Ghost<int>,
    Ghost(os): Ghost<Seq<int>>,
    Ghost(ls): Ghost<Seq<int>>,
    Ghost(hb): Ghost<Seq<int>>,
) -> (r: bool)
    requires
        code_w(*old(cd), es, k, os, ls, hb, k),
        k < es.len(),
        es[k] is Bar,
        es[0] is Open,
        small(k + 1, os.len()),
    ensures
        r ==> code_at(*final(cd), es, k + 1, os, ls.update(os.len() - 1, k), hb.push(k), k + 1),
{
    let ghost d = cd.frames@.len();
    let ghost a = comp(es, k, d);
    let ghost b = comp(es, k + 1, d);
    let ghost l = ls[d - 1];
    let ghost fh = fhs(cd.frames@);
    proof {
        lemma_comp(es, k, d);
        lemma_comp(es, k + 1, d);
        lemma_lay_bounds(es, k, os, ls, hb, fh);
        lemma_frames_order(es, k, os, ls, hb, fh);
        lemma_inv_bar_at(es, k, os, ls, hb, fh);
        lemma_inv_bar(es, k, os, ls, hb, fh);
        lemma_bar_slot(es, k, d, l);
        lemma_bar_cpos(es, k, d, l);
        lemma_bar_code(es, k, d, l, k);
        lemma_bar_code(es, k, d, l, l + 1);
        lemma_wcode_prefix(a, k, l + 1, k);
        crate::compile::gseq::lemma_gtables_bound(a, k);
        assert(frame_at(cd.frames@[d - 1], a, os[d - 1], l));
    }
    let n = cd.frames.len();
    let fbar = cd.frames[n - 1].bar;
    let fopen = cd.frames[n - 1].open;
    let fcap = cd.frames[n - 1].cap;
    let freg = cd.frames[n - 1].reg;
    let fholes = cd.frames[n - 1].holes;
    let s = if fbar {
        cd.frames[n - 1].last_jump + 1
    } else if fcap {
        fopen + 1
    } else {
        fopen
    };
    let len = cd.insts.len();
    proof {
        assert(s as int == cpos(a, l + 1));
        assert(len as int == cpos(a, k));
    }
    if cd.insts.try_reserve(2).is_err() {
        return false;
    }
    insert(&mut cd.insts, s, Inst::Split { first: (s + 1) as u32, second: (len + 2) as u32 });
    let j = cd.insts.len();
    if try_push(&mut cd.insts, Inst::Jump(HOLE)).is_err() || try_push(&mut cd.holes, j).is_err() {
        return false;
    }
    cd.frames.set(n - 1, Frame { open: fopen, cap: fcap, reg: freg, bar: true, last_jump: j, holes: fholes });
    proof {
        let fb = super::grp_layout::facts(b, k);
        super::grp_layout::lemma_ecode_of(b, k);
        lemma_scan_step(b, k + 1, 0);
        assert(gclose(b, k) == k + 1 && nxt(b, k) == k + 1);
        assert(!fb.alt);
        assert(super::grp_layout::hole(b, k + 1, k));
        assert(super::grp_layout::ecode_h(fb, true) =~= seq![Inst::Jump(HOLE)]);
        assert(wcode(b, k + 1, k + 1) == wcode(b, k + 1, k) + super::grp_layout::ecode_h(fb, true));
        assert(cd.insts@ =~= wcode(b, k + 1, k + 1));
        assert forall|i: int| 0 <= i < k implies #[trigger] a[i] == b[i] by {}
        lemma_tables_prefix(a, b, k);
        lemma_counts_prefix(a, b, k);
        assert(gcls(b, k + 1) =~= gcls(b, k));
        assert(glits(b, k + 1) =~= glits(b, k));
        assert(gnr(b, k + 1) == gnr(b, k));
        assert(fhs(cd.frames@) =~= fh);
        let ls2 = ls.update(d - 1, k);
        assert forall|x: int| 0 <= x < d implies frame_at(#[trigger] cd.frames@[x], b, os[x], ls2[x]) by {
            let o = os[x];
            assert(a[o] == b[o]);
            lemma_counts_prefix(a, b, o);
            if x < d - 1 {
                assert(cd.frames@[x] == old(cd).frames@[x]);
                assert(ls2[x] == ls[x]);
                assert(ls[x] < os[d - 1]);
                assert(frame_at(old(cd).frames@[x], a, os[x], ls[x]));
            } else {
                assert(os[d - 1] <= l);
            }
        }
        assert forall|h: int| 0 <= h < hb.len() + 1 implies #[trigger] cd.holes@[h] as int == cpos(b, hb.push(k)[h]) by {
            if h < hb.len() {
                assert(hb.push(k)[h] == hb[h]);
                assert(hb[h] <= l);
            }
        }
        assert forall|i: int| k + 1 <= i < k + 1 implies #[trigger] pchar(es, i) by {}
    }
    true
}

/// At a `)` read at `k`, the run emitted: the `Jump`s of the innermost
/// open group's `|`s go to the code's end, and its holes go.
// Positions are below `SEQ_MAX`, so `as u32` keeps their values.
#[allow(clippy::cast_possible_truncation)]
fn fill_holes<U: CodeUnit>(
    cd: &mut Code<U>,
    Ghost(es): Ghost<Seq<GTok>>,
    Ghost(k): Ghost<int>,
    Ghost(os): Ghost<Seq<int>>,
    Ghost(ls): Ghost<Seq<int>>,
    Ghost(hb): Ghost<Seq<int>>,
)
    requires
        code_w(*old(cd), es, k, os, ls, hb, k),
        k < es.len(),
    ensures
        final(cd).insts@ == wcode(comp(es, k, os.len()), k + 1, k),
        final(cd).holes@ == old(cd).holes@.subrange(0, old(cd).frames@[os.len() - 1].holes as int),
        final(cd).frames@ == old(cd).frames@,
        final(cd).literals@ == old(cd).literals@,
        final(cd).classes@ == old(cd).classes@,
        final(cd).caps == old(cd).caps,
        final(cd).run == old(cd).run,
{
    let ghost d = cd.frames@.len();
    let ghost a = comp(es, k, d);
    let ghost fh = fhs(cd.frames@);
    proof {
        lemma_lay_bounds(es, k, os, ls, hb, fh);
        lemma_fill_start(es, k, os, ls, hb, fh);
        lemma_wcode_len(a, k, k);
        assert(fh[d - 1] == cd.frames@[d - 1].holes as int);
    }
    let from = cd.frames[cd.frames.len() - 1].holes;
    let at = cd.insts.len();
    let mut h = from;
    while h < cd.holes.len()
        invariant
            from as int == fh[d - 1],
            fh[d - 1] <= h <= cd.holes@.len(),
            cd.holes@ == old(cd).holes@,
            cd.holes@.len() == hb.len(),
            forall|y: int| 0 <= y < hb.len() ==> #[trigger] cd.holes@[y] as int == cpos(a, hb[y]),
            at as int == cpos(a, k),
            cd.insts@ == super::grp_layout::wfill(a, k, k, super::grp_layout::fill_lim(hb, k, h as int)),
            cd.insts@.len() == cpos(a, k),
            cd.frames@ == old(cd).frames@,
            cd.literals@ == old(cd).literals@,
            cd.classes@ == old(cd).classes@,
            cd.caps == old(cd).caps,
            cd.run == old(cd).run,
            lay_inv(es, k, os, ls, hb, fh),
            k < es.len(),
            small(k, d),
            os.len() == d,
            fh.len() == d,
            a == comp(es, k, d),
        decreases cd.holes@.len() - h,
    {
        let p = cd.holes[h];
        proof {
            super::grp_layout::lemma_fill_next(es, k, os, ls, hb, fh, h as int);
            assert(p as int == cpos(a, hb[h as int]));
            assert(p < cd.insts@.len());
        }
        cd.insts.set(p, Inst::Jump(at as u32));
        proof {
            assert(cd.insts@ =~= super::grp_layout::wfill(a, k, k, super::grp_layout::fill_lim(hb, k, h + 1)));
        }
        h += 1;
    }
    cd.holes.truncate(from);
    proof {
        super::grp_layout::lemma_wfill_ends(a, k, k);
    }
}

/// The outer group's `)`, the last element, read at `k` with only that
/// group open, the run emitted: its `|`s' `Jump`s go to the code's end,
/// which is then `gcode` of every element, and `Match` follows.
pub(super) fn finish<U: CodeUnit>(
    cd: &mut Code<U>,
    Ghost(es): Ghost<Seq<GTok>>,
    Ghost(k): Ghost<int>,
    Ghost(os): Ghost<Seq<int>>,
    Ghost(ls): Ghost<Seq<int>>,
    Ghost(hb): Ghost<Seq<int>>,
) -> (r: bool)
    requires
        code_w(*old(cd), es, k, os, ls, hb, k),
        k == es.len() - 1,
        es[k] == GTok::Close(false),
        es[0] == GTok::Open(false),
        os.len() == 1,
    ensures
        r ==> final(cd).insts@ == crate::compile::gseq::gcode(es, es.len() as int).push(Inst::Match),
        final(cd).literals@ == old(cd).literals@,
        final(cd).classes@ == old(cd).classes@,
        final(cd).caps == old(cd).caps,
{
    let ghost a = comp(es, k, 1);
    proof {
        super::grp_layout::lemma_comp_last(es);
        assert(a == es);
        lemma_lay_bounds(es, k, os, ls, hb, fhs(cd.frames@));
    }
    fill_holes(cd, Ghost(es), Ghost(k), Ghost(os), Ghost(ls), Ghost(hb));
    proof {
        let n = es.len() as int;
        assert forall|i: int| 0 <= i < k implies !#[trigger] hole(es, k + 1, i) by {
            if hole(es, k + 1, i) {
                assert(hole(comp(es, k, os.len()), k, i));
            }
        }
        lemma_wcode_gcode(es, k + 1, k);
        // The outer `(` is element 0, and its `)` the last one.
        assert(os[0] == 0);
        assert(gclose(es, 0) == k);
        crate::compile::gseq::lemma_gop_close(es, 0);
        assert(crate::compile::gseq::ecode(es, k) =~= Seq::<Inst>::empty());
        assert(crate::compile::gseq::gcode(es, n) == crate::compile::gseq::gcode(es, k) + crate::compile::gseq::ecode(es, k));
        assert(cd.insts@ =~= crate::compile::gseq::gcode(es, n));
    }
    try_push(&mut cd.insts, Inst::Match).is_ok()
}

/// A `)`, plain or `?`, read at `k`, the run emitted: the `Jump`s of its
/// group's `|`s go to the code's end, an optional group's `Split` is put
/// in at the start of the group's code, on into it or past its end, and
/// a capturing group's `Capture` follows.
// Positions are below `SEQ_MAX`, so `as u32` keeps their values.
#[allow(clippy::cast_possible_truncation)]
pub(super) fn close_step<U: CodeUnit>(
    cd: &mut Code<U>,
    q: bool,
    Ghost(es): Ghost<Seq<GTok>>,
    Ghost(k): Ghost<int>,
    Ghost(os): Ghost<Seq<int>>,
    Ghost(ls): Ghost<Seq<int>>,
    Ghost(hb): Ghost<Seq<int>>,
) -> (r: bool)
    requires
        code_w(*old(cd), es, k, os, ls, hb, k),
        k < es.len(),
        es[k] == GTok::Close(q),
        es[0] is Open,
        os.len() >= 2,
        small(k + 1, os.len()),
    ensures
        r ==> code_at(
            *final(cd),
            es,
            k + 1,
            os.drop_last(),
            ls.drop_last(),
            hb.subrange(0, old(cd).frames@[os.len() - 1].holes as int),
            k + 1,
        ),
{
    let ghost d = cd.frames@.len();
    let ghost a = comp(es, k, d);
    let ghost b = comp(es, k + 1, (d - 1) as nat);
    let ghost o = os[d - 1];
    let ghost fh = fhs(cd.frames@);
    proof {
        lemma_comp(es, k, d);
        lemma_comp(es, k + 1, (d - 1) as nat);
        lemma_lay_bounds(es, k, os, ls, hb, fh);
        lemma_frames_order(es, k, os, ls, hb, fh);
        lemma_inv_close(es, k, os, ls, hb, fh);
        lemma_fill_start(es, k, os, ls, hb, fh);
        lemma_wcode_len(a, k, k);
        crate::compile::gseq::lemma_gtables_bound(a, k);
        assert(frame_at(cd.frames@[d - 1], a, o, ls[d - 1]));
        assert(fh[d - 1] == cd.frames@[d - 1].holes as int);
        super::grp_layout::lemma_gnr_le(a, o);
    }
    fill_holes(cd, Ghost(es), Ghost(k), Ghost(os), Ghost(ls), Ghost(hb));
    let Some(f) = cd.frames.pop() else {
        return false;
    };
    let at = cd.insts.len();
    proof {
        lemma_wcode_len(a, k + 1, k);
        assert(at as int == cpos(a, k));
    }
    if q {
        proof {
            super::grp_layout::lemma_inv_opt_at(es, k, os, ls, hb, fh);
            super::grp_layout::lemma_opt_code(es, k, d, o, k);
            super::grp_layout::lemma_opt_code(es, k, d, o, o);
            lemma_wcode_prefix(a, k + 1, o, k);
            lemma_wcode_len(a, k + 1, k);
        }
        if cd.insts.try_reserve(1).is_err() {
            return false;
        }
        let past = if f.cap {
            at + 2
        } else {
            at + 1
        };
        insert(&mut cd.insts, f.open, Inst::Split { first: (f.open + 1) as u32, second: past as u32 });
    }
    if f.cap && try_push(&mut cd.insts, Inst::Capture { group: f.reg + 1, reg: f.reg }).is_err() {
        return false;
    }
    proof {
        lemma_close_after(*old(cd), *cd, f, q, es, k, os, ls, hb);
    }
    true
}

/// The rest of [`close_step`]'s proof: the code, tables, open groups and
/// holes after the `)`.
proof fn lemma_close_after<U: CodeUnit>(
    c0: Code<U>,
    c1: Code<U>,
    f: Frame,
    q: bool,
    es: Seq<GTok>,
    k: int,
    os: Seq<int>,
    ls: Seq<int>,
    hb: Seq<int>,
)
    requires
        code_w(c0, es, k, os, ls, hb, k),
        k < es.len(),
        es[k] == GTok::Close(q),
        os.len() >= 2,
        small(k + 1, os.len()),
        c0.frames@.len() == os.len(),
        f == c0.frames@[os.len() - 1],
        c1.frames@ == c0.frames@.drop_last(),
        c1.holes@ == c0.holes@.subrange(0, f.holes as int),
        c1.literals@ == c0.literals@,
        c1.classes@ == c0.classes@,
        c1.caps == c0.caps,
        c1.run == 0,
        ({
            let d = os.len();
            let a = comp(es, k, d);
            let o = os[d - 1];
            let x = Inst::Split {
                first: (cpos(a, o) + 1) as u32,
                second: (cpos(a, k) + 1 + if f.cap {
                    1int
                } else {
                    0int
                }) as u32,
            };
            &&& q && !f.cap ==> c1.insts@ == ins(wcode(a, k + 1, k), cpos(a, o), x)
            &&& q && f.cap ==> c1.insts@ == ins(wcode(a, k + 1, k), cpos(a, o), x).push(Inst::Capture { group: (f.reg + 1) as u32, reg: f.reg })
            &&& !q && f.cap ==> c1.insts@ == wcode(a, k + 1, k).push(Inst::Capture { group: (f.reg + 1) as u32, reg: f.reg })
            &&& !q && !f.cap ==> c1.insts@ == wcode(a, k + 1, k)
            &&& f.reg + 1 <= u32::MAX
        }),
    ensures
        code_at(c1, es, k + 1, os.drop_last(), ls.drop_last(), hb.subrange(0, f.holes as int), k + 1),
{
    let d = os.len();
    let a = comp(es, k, d);
    let b = comp(es, k + 1, (d - 1) as nat);
    let fh = fhs(c0.frames@);
    lemma_comp(es, k, d);
    lemma_comp(es, k + 1, (d - 1) as nat);
    lemma_inv_close(es, k, os, ls, hb, fh);
    assert(fh[d as int - 1] == f.holes as int);
    assert(fhs(c1.frames@) =~= fh.drop_last());
    assert forall|i: int| 0 <= i < k implies #[trigger] a[i] == b[i] by {}
    lemma_tables_prefix(a, b, k);
    lemma_counts_prefix(a, b, k);
    assert(gcls(b, k + 1) =~= gcls(b, k));
    assert(glits(b, k + 1) =~= glits(b, k));
    assert(gnr(b, k + 1) == gnr(b, k));
    lemma_close_code(c0, c1, f, q, es, k, os, ls, hb);
    lemma_close_rest(c0, c1, f, q, es, k, os, ls, hb);
    assert forall|i: int| k + 1 <= i < k + 1 implies #[trigger] pchar(es, i) by {}
}

/// [`close_step`]'s code: the code of the completion after the `)`.
#[verifier::spinoff_prover]
proof fn lemma_close_code<U: CodeUnit>(
    c0: Code<U>,
    c1: Code<U>,
    f: Frame,
    q: bool,
    es: Seq<GTok>,
    k: int,
    os: Seq<int>,
    ls: Seq<int>,
    hb: Seq<int>,
)
    requires
        code_w(c0, es, k, os, ls, hb, k),
        k < es.len(),
        es[k] == GTok::Close(q),
        os.len() >= 2,
        small(k + 1, os.len()),
        c0.frames@.len() == os.len(),
        f == c0.frames@[os.len() - 1],
        ({
            let d = os.len();
            let a = comp(es, k, d);
            let o = os[d - 1];
            let x = Inst::Split {
                first: (cpos(a, o) + 1) as u32,
                second: (cpos(a, k) + 1 + if f.cap {
                    1int
                } else {
                    0int
                }) as u32,
            };
            &&& q && !f.cap ==> c1.insts@ == ins(wcode(a, k + 1, k), cpos(a, o), x)
            &&& q && f.cap ==> c1.insts@ == ins(wcode(a, k + 1, k), cpos(a, o), x).push(Inst::Capture { group: (f.reg + 1) as u32, reg: f.reg })
            &&& !q && f.cap ==> c1.insts@ == wcode(a, k + 1, k).push(Inst::Capture { group: (f.reg + 1) as u32, reg: f.reg })
            &&& !q && !f.cap ==> c1.insts@ == wcode(a, k + 1, k)
            &&& f.reg + 1 <= u32::MAX
        }),
    ensures
        c1.insts@ == wcode(comp(es, k + 1, (os.len() - 1) as nat), k + 1, k + 1),
{
    let d = os.len();
    let a = comp(es, k, d);
    let b = comp(es, k + 1, (d - 1) as nat);
    let o = os[d - 1];
    let fh = fhs(c0.frames@);
    lemma_comp(es, k, d);
    lemma_comp(es, k + 1, (d - 1) as nat);
    lemma_lay_bounds(es, k, os, ls, hb, fh);
    super::grp_layout::lemma_rel_close(es, k, d);
    assert(gclose(a, o) == k);
    assert(gclose(b, o) == k);
    crate::compile::gseq::lemma_gop_close(a, o);
    crate::compile::gseq::lemma_gop_close(b, o);
    if q {
        super::grp_layout::lemma_inv_opt_at(es, k, os, ls, hb, fh);
        super::grp_layout::lemma_opt_code(es, k, d, o, k);
    } else {
        super::grp_layout::lemma_comp_close_eq(es, k, d);
    }
    // The code of the `)` itself.
    let fb = super::grp_layout::facts(b, k);
    super::grp_layout::lemma_ecode_of(b, k);
    assert(!super::grp_layout::hole(b, k + 1, k));
    assert(fb.cap == (b[o] == GTok::Open(true)));
    assert(fb.reg == gnr(b, o));
    assert(wcode(b, k + 1, k + 1) == wcode(b, k + 1, k) + super::grp_layout::ecode_h(fb, false));
    if q {
        assert(fb.cap == (a[o] == GTok::Open(true)));
        assert(f.cap == (a[o] == GTok::Open(true)));
        assert(super::grp_layout::opt_split_at(es, k, d, o) == Inst::Split {
            first: (cpos(a, o) + 1) as u32,
            second: (cpos(a, k) + 1 + if f.cap {
                1int
            } else {
                0int
            }) as u32,
        });
        assert forall|x: int| 0 <= x < o implies #[trigger] a[x] == b[x] by {
            super::grp_layout::lemma_opt_facts(es, k, d, o, x);
        }
        super::grp_layout::lemma_counts_prefix(a, b, o);
        assert(fb.reg == f.reg as int);
        assert(c1.insts@ =~= wcode(b, k + 1, k + 1));
    } else {
        assert(b == a);
        assert(fb.cap == f.cap && fb.reg == f.reg as int);
        assert(c1.insts@ =~= wcode(b, k + 1, k + 1));
    }
}

/// [`close_step`]'s open groups and holes after the `)`: those around
/// it, their positions all before the group's `(`, as they were.
#[verifier::spinoff_prover]
proof fn lemma_close_rest<U: CodeUnit>(
    c0: Code<U>,
    c1: Code<U>,
    f: Frame,
    q: bool,
    es: Seq<GTok>,
    k: int,
    os: Seq<int>,
    ls: Seq<int>,
    hb: Seq<int>,
)
    requires
        code_w(c0, es, k, os, ls, hb, k),
        k < es.len(),
        es[k] == GTok::Close(q),
        os.len() >= 2,
        small(k + 1, os.len()),
        c0.frames@.len() == os.len(),
        f == c0.frames@[os.len() - 1],
        c1.frames@ == c0.frames@.drop_last(),
        c1.holes@ == c0.holes@.subrange(0, f.holes as int),
    ensures
        forall|x: int| 0 <= x < os.len() - 1 ==> frame_at(
            #[trigger] c1.frames@[x],
            comp(es, k + 1, (os.len() - 1) as nat),
            os.drop_last()[x],
            ls.drop_last()[x],
        ),
        forall|h: int| 0 <= h < f.holes ==> #[trigger] c1.holes@[h] as int == cpos(
            comp(es, k + 1, (os.len() - 1) as nat),
            hb.subrange(0, f.holes as int)[h],
        ),
{
    let d = os.len();
    let a = comp(es, k, d);
    let b = comp(es, k + 1, (d - 1) as nat);
    let o = os[d - 1];
    let fh = fhs(c0.frames@);
    lemma_comp(es, k, d);
    lemma_comp(es, k + 1, (d - 1) as nat);
    lemma_lay_bounds(es, k, os, ls, hb, fh);
    lemma_frames_order(es, k, os, ls, hb, fh);
    assert(fh[d as int - 1] == f.holes as int);
    assert(f.holes <= hb.len() && f.holes <= c0.holes@.len());
    assert forall|i: int| 0 <= i < k implies #[trigger] a[i] == b[i] by {}
    if q {
        super::grp_layout::lemma_inv_opt_at(es, k, os, ls, hb, fh);
        super::grp_layout::lemma_opt_cpos(es, k, d, o);
    } else {
        super::grp_layout::lemma_comp_close_eq(es, k, d);
    }
    // Every position up to `o` is as it was.
    assert forall|y: int| 0 <= y <= o implies #[trigger] cpos(b, y) == cpos(a, y) by {
        if q {
            assert(cpos(b, y) == cpos(a, y) + if y > o {
                1int
            } else {
                0int
            });
        }
    }
    let os2 = os.drop_last();
    let ls2 = ls.drop_last();
    assert forall|x: int| 0 <= x < d - 1 implies frame_at(#[trigger] c1.frames@[x], b, os2[x], ls2[x]) by {
        assert(c1.frames@[x] == c0.frames@[x]);
        assert(os2[x] == os[x] && ls2[x] == ls[x]);
        assert(ls[x] < o);
        let y = os[x];
        assert(a[y] == b[y]);
        lemma_counts_prefix(a, b, y);
        assert(frame_at(c0.frames@[x], a, os[x], ls[x]));
    }
    let hb2 = hb.subrange(0, f.holes as int);
    assert forall|h: int| 0 <= h < hb2.len() implies #[trigger] c1.holes@[h] as int == cpos(b, hb2[h]) by {
        assert(hb2[h] == hb[h]);
        assert(c1.holes@[h] == c0.holes@[h]);
        assert(hb[h] <= ls[d - 2]);
        assert(ls[d - 2] < o);
    }
    assert forall|i: int| k + 1 <= i < k + 1 implies #[trigger] pchar(es, i) by {}
}

/// A literal character `ch`, its code unit `unit`, read at `k`: one more
/// of the run held back.
#[allow(clippy::too_many_arguments)]
pub(super) fn take_char<U: CodeUnit>(
    cd: &mut Code<U>,
    ch: u32,
    unit: U,
    Ghost(es): Ghost<Seq<GTok>>,
    Ghost(k): Ghost<int>,
    Ghost(os): Ghost<Seq<int>>,
    Ghost(ls): Ghost<Seq<int>>,
    Ghost(hb): Ghost<Seq<int>>,
    Ghost(rs): Ghost<int>,
) -> (r: bool)
    requires
        code_at(*old(cd), es, k, os, ls, hb, rs),
        k < es.len(),
        es[k] == GTok::P(Tok::Char(ch)),
        unit.spec_value() == ch,
        small(k + 1, os.len()),
    ensures
        r ==> code_at(*final(cd), es, k + 1, os, ls, hb, rs),
{
    let ghost d = cd.frames@.len();
    let ghost a = comp(es, k, d);
    let ghost b = comp(es, k + 1, d);
    proof {
        lemma_comp(es, k, d);
        lemma_comp(es, k + 1, d);
        lemma_lay_bounds(es, k, os, ls, hb, fhs(cd.frames@));
        lemma_inv_piece(es, k, os, ls, hb, fhs(cd.frames@));
        assert(tr_at(es, k, d, d));
        if rs == k && k > 0 {
            assert(!pchar(es, k - 1));
        }
        lemma_tr_code(es, k, d, d, rs);
        lemma_tr_cpos(es, k, d, d);
        assert forall|i: int| 0 <= i < k implies #[trigger] a[i] == b[i] by {}
        if rs > 0 {
            assert(!pchar(a, rs - 1));
        }
        lemma_tables_prefix(a, b, rs);
        lemma_counts_prefix(a, b, k);
        assert(gnr(b, k + 1) == gnr(b, k));
        lemma_frames_same(cd.frames@, a, b, k, os, ls);
    }
    if cd.run == 0 {
        cd.run_ch = ch;
        cd.run_first = Some(unit);
    } else {
        if cd.run == 1 {
            let first = match cd.run_first {
                Some(u) => u,
                None => return false,
            };
            let mut units = Vec::new();
            if try_push(&mut units, first).is_err() {
                return false;
            }
            cd.run_units = units;
        }
        if try_push(&mut cd.run_units, unit).is_err() {
            return false;
        }
        proof {
            assert forall|i: int| rs <= i < k implies #[trigger] pchar(a, i) by {
                assert(pchar(es, i));
            }
            lemma_run_chars_more(a, b, rs, k);
            if old(cd).run == 1 {
                assert(run_chars(a, rs) =~= seq![tok_char(a[rs]->P_0)]) by {
                    assert(run_chars(a, k) =~= Seq::<u32>::empty());
                }
            }
            assert(unit_values(cd.run_units@) =~= run_chars(b, rs));
        }
    }
    cd.run += 1;
    proof {
        assert forall|i: int| rs <= i < k + 1 implies #[trigger] pchar(es, i) by {
            if i < k {
                assert(pchar(es, i));
            }
        }
        assert forall|h: int| 0 <= h < hb.len() implies #[trigger] cd.holes@[h] as int == cpos(b, hb[h]) by {
            assert(cd.holes@[h] as int == cpos(a, hb[h]));
            assert(hb[h] < k);
        }
    }
    true
}

// ---- The possessive mask ----

/// The elements `es` of a pattern of alternatives and groups as tokens
/// for a mask: a piece its own token, any other element `Tok::Other`,
/// which is no repeat (so an optional group's `)?` takes no bit).
pub(crate) open spec fn gmask_toks(es: Seq<GTok>) -> Seq<cg_pcre2_syntax::subset::Tok> {
    Seq::new(
        es.len(),
        |i: int|
            match es[i] {
                GTok::P(x) => x,
                _ => cg_pcre2_syntax::subset::Tok::Other,
            },
    )
}

/// `mask`, when it is some, is the possessive piece repeats of the
/// elements `es`: bit `i` for the `i`th repeated piece, with their number
/// ([`super::mask_is`] of [`gmask_toks`]).
pub(crate) open spec fn gmask_is(es: Seq<GTok>, mask: super::Mask) -> bool {
    super::mask_is(gmask_toks(es), mask)
}

// ---- One element ----

/// The greed of the repeated piece `pc`, element `t` of the elements
/// `ts`: possessive when auto-possessification is `on` and chooses it
/// ([`gchosen_at`]), else as written, `UNGREEDY` applied.
pub(super) open spec fn pgreed(pc: super::Piece, ts: Seq<GTok>, on: bool, t: int, c: u32) -> cg_pcre2_syntax::ast::Greed {
    if on && crate::compile::gseq::gchosen_at(ts, t) {
        cg_pcre2_syntax::ast::Greed::Possessive
    } else {
        cg_pcre2_syntax::subset::rep_greed(super::suffix_greed(pc.suffix), c)
    }
}

/// Element `t` of a pattern's elements `ts`, read as `el`, is element
/// `t + 1` of the possessed elements read as one outer group: a piece
/// with its greed ([`pgreed`]), any other element as it is.
proof fn lemma_el_at(ts: Seq<GTok>, on: bool, t: int, el: super::grp_common::El, c: u32)
    requires
        0 <= t < ts.len(),
        ts[t] == super::grp_common::el_tok(el, c),
    ensures
        ({
            let es = crate::compile::gseq::wrap(crate::compile::gseq::gpossessed(ts, on));
            &&& es.len() == ts.len() + 2
            &&& !(el is Piece) ==> es[t + 1] == super::grp_common::el_tok(el, c)
            &&& el matches super::grp_common::El::Piece(pc) ==> es[t + 1] == GTok::P(
                super::piece_tok(pc, c, pgreed(pc, ts, on, t, c)),
            )
        }),
{
    let ps = crate::compile::gseq::gpossessed(ts, on);
    let es = crate::compile::gseq::wrap(ps);
    assert(es[t + 1] == ps[t]);
    if let super::grp_common::El::Piece(pc) = el {
        let it = super::it_tok(pc.item, c);
        assert(!(it is Rep)) by {
            if pc.item.kind == 1 {
                assert(!(cg_pcre2_syntax::subset::tok_of(super::dot_kind(c)) is Rep));
            }
        }
    }
}

/// The `Assert` of `$` (`dollar`) or `^` under the compile options `c`.
fn anc_inst(dollar: bool, endonly: bool, Ghost(c): Ghost<u32>) -> (r: Inst)
    requires
        endonly == (c & cg_pcre2_syntax::parse::opt::DOLLAR_ENDONLY != 0),
    ensures
        r == Inst::Assert(crate::compile::gseq::vm_anc(super::grp_common::anc_of(dollar, c))),
{
    if dollar {
        Inst::Assert(crate::vm::Anchor::Dollar { endonly })
    } else {
        Inst::Assert(crate::vm::Anchor::Circ)
    }
}

/// The ghost positions [`code_at`] reads the code by: the open groups'
/// `(`s and last separators, the holes, and where the run of literal
/// characters held back starts.
pub(super) type Lay = (Seq<int>, Seq<int>, Seq<int>, int);

/// The element `el` read at `s`, element `k` of `es`, compiled: a literal
/// character held back, or the run emitted and the element's code after
/// it. `false` when it cannot allocate, or the element is one the steps
/// take no proof of: a group nested 16 deep, a `)` of the outer group, or
/// more groups than registers.
// Nested `if let`s, not a let chain, which Verus does not support.
#[allow(clippy::too_many_arguments, clippy::collapsible_if)]
fn step_code<U: CodeUnit>(
    Ghost(pat): Ghost<Seq<U>>,
    cd: &mut Code<U>,
    el: &super::grp_common::El,
    mode: crate::vm::RepeatMode,
    caseless: bool,
    dotall: bool,
    endonly: bool,
    Ghost(c): Ghost<u32>,
    Ghost(g): Ghost<cg_pcre2_syntax::ast::Greed>,
    Ghost(s): Ghost<int>,
    Ghost(es): Ghost<Seq<GTok>>,
    Ghost(k): Ghost<int>,
    Ghost(lay): Ghost<Lay>,
) -> (r: (bool, Ghost<Lay>))
    requires
        code_at(*old(cd), es, k, lay.0, lay.1, lay.2, lay.3),
        k + 1 < es.len(),
        k < crate::compile::subset::SEQ_MAX,
        es[0] == GTok::Open(false),
        !(*el is Piece) ==> es[k] == super::grp_common::el_tok(*el, c),
        el matches super::grp_common::El::Piece(pc) ==> {
            &&& es[k] == GTok::P(super::piece_tok(*pc, c, g))
            &&& super::read_ok(pat, s, *pc, c)
            &&& pc.quant != 0 ==> mode == crate::compile::subset::rep_mode(g)
        },
        caseless == (c & cg_pcre2_syntax::parse::opt::CASELESS != 0),
        dotall == (c & cg_pcre2_syntax::parse::opt::DOTALL != 0),
        endonly == (c & cg_pcre2_syntax::parse::opt::DOLLAR_ENDONLY != 0),
    ensures
        r.0 ==> code_at(*final(cd), es, k + 1, r.1@.0, r.1@.1, r.1@.2, r.1@.3),
{
    let ghost os = lay.0;
    let ghost ls = lay.1;
    let ghost hb = lay.2;
    let ghost rs = lay.3;
    if cd.frames.len() >= 16 {
        return (false, Ghost(lay));
    }
    proof {
        assert(small(k + 1, os.len() + 1));
    }
    if let super::grp_common::El::Piece(pc) = el {
        if pc.quant == 0 && pc.item.kind == 0 && !caseless {
            proof {
                assert(super::piece_tok(*pc, c, g) == Tok::Char(pc.item.ch));
                assert(pc.item.end == s + cg_pcre2_syntax::subset::tok_len(pat, s));
                assert(pc.item.end <= pc.next);
            }
            // An escaped character's unit is not the pattern's last.
            let Some(unit) = U::from_value(pc.item.ch) else {
                return (false, Ghost(lay));
            };
            let ok = take_char(cd, pc.item.ch, unit, Ghost(es), Ghost(k), Ghost(os), Ghost(ls), Ghost(hb), Ghost(rs));
            return (ok, Ghost(lay));
        }
    }
    if !flush(cd, Ghost(es), Ghost(k), Ghost(os), Ghost(ls), Ghost(hb), Ghost(rs)) {
        return (false, Ghost(lay));
    }
    match el {
        super::grp_common::El::Piece(pc) => {
            proof {
                super::lemma_item_ok(pat, s, *pc, c);
                assert(!(super::piece_tok(*pc, c, g) is Char));
            }
            let ok = emit_piece(cd, pc, mode, caseless, dotall, Ghost(c), Ghost(g), Ghost(es), Ghost(k), Ghost(os), Ghost(ls), Ghost(hb));
            (ok, Ghost((os, ls, hb, k + 1)))
        },
        super::grp_common::El::Anc(d) => {
            let ok = emit_anchor(cd, anc_inst(*d, endonly, Ghost(c)), Ghost(es), Ghost(k), Ghost(os), Ghost(ls), Ghost(hb));
            (ok, Ghost((os, ls, hb, k + 1)))
        },
        super::grp_common::El::Open(b) => {
            if cd.caps >= 0x1000_0000 {
                return (false, Ghost(lay));
            }
            let ok = open_group(cd, *b, Ghost(es), Ghost(k), Ghost(os), Ghost(ls), Ghost(hb));
            (ok, Ghost((os.push(k), ls.push(k), hb, k + 1)))
        },
        super::grp_common::El::Bar => {
            let ok = bar_step(cd, Ghost(es), Ghost(k), Ghost(os), Ghost(ls), Ghost(hb));
            (ok, Ghost((os, ls.update(os.len() - 1, k), hb.push(k), k + 1)))
        },
        super::grp_common::El::Close(q) => {
            let n = cd.frames.len();
            if n < 2 {
                return (false, Ghost(lay));
            }
            let ghost hb2 = hb.subrange(0, cd.frames@[n - 1].holes as int);
            proof {
                let a = comp(es, k, os.len());
                lemma_lay_bounds(es, k, os, ls, hb, fhs(cd.frames@));
                assert(frame_at(cd.frames@[n - 1], a, os[n - 1], ls[n - 1]));
                assert(a[os[n - 1]] is Open);
            }
            let ok = close_step(cd, *q, Ghost(es), Ghost(k), Ghost(os), Ghost(ls), Ghost(hb));
            (ok, Ghost((os.drop_last(), ls.drop_last(), hb2, k + 1)))
        },
    }
}

/// The code before any element but the outer group's `(`: none, that
/// group open.
proof fn lemma_code_start<U: CodeUnit>(cd: Code<U>, es: Seq<GTok>)
    requires
        es.len() >= 2,
        es[0] == GTok::Open(false),
        cd.insts@.len() == 0,
        cd.literals@.len() == 0,
        cd.classes@.len() == 0,
        cd.frames@.len() == 1,
        cd.frames@[0] == (Frame { open: 0, cap: false, reg: 0, bar: false, last_jump: 0, holes: 0 }),
        cd.holes@.len() == 0,
        cd.caps == 0,
        cd.run == 0,
    ensures
        code_at(cd, es, 1, seq![0int], seq![0int], Seq::empty(), 1),
{
    let a = comp(es, 1, 1);
    lemma_comp(es, 1, 1);
    super::grp_layout::lemma_inv_start(es);
    assert(fhs(cd.frames@) =~= seq![0int]);
    super::grp_layout::lemma_ecode_of(a, 0);
    lemma_scan_step(a, 1, 0);
    assert(wcode(a, 1, 0) =~= Seq::<Inst>::empty());
    assert(cd.insts@ =~= wcode(a, 1, 1));
    assert(!crate::compile::gseq::lit_start(a, 0));
    assert(a[0] == GTok::Open(false));
    assert(glits(a, 0) =~= Seq::<Seq<u32>>::empty());
    assert(gcls(a, 0) =~= Seq::<ISet<u32>>::empty());
    assert(glits(a, 1) =~= Seq::<Seq<u32>>::empty());
    assert(gcls(a, 1) =~= Seq::<ISet<u32>>::empty());
    assert(cd.literals@ =~= Seq::<Vec<U>>::empty());
    assert(cd.classes@ =~= Seq::<Class>::empty());
    assert(values_of(cd.literals@) =~= glits(a, 1));
    assert(class_sets(cd.classes@) =~= gcls(a, 1));
    assert(frame_at(cd.frames@[0], a, 0, 0));
}

// ---- The program ----

/// What the grouped direct emit makes of a pattern of alternatives and
/// groups whose elements, their repeats possessed, are `ps`, under
/// `options` with `tables`: `gprog`, its literals and classes, a
/// register for each capturing group and no other side table, and the
/// settings the IR path copies from the options.
pub(crate) open spec fn gprogram<U: CodeUnit>(
    p: &crate::vm::Program<U>,
    ps: Seq<GTok>,
    options: &crate::options::CompileOptions,
    tables: crate::tables::Tables,
) -> bool {
    let es = crate::compile::gseq::wrap(ps);
    &&& p.insts@ == crate::compile::gseq::gprog(ps)
    &&& crate::compile::subset::lit_values(p) == glits(es, es.len() as int)
    &&& crate::compile::subset::class_values(p) == gcls(es, es.len() as int)
    &&& crate::compile::subset::plain_classes(p)
    &&& crate::compile::gseq::gbare(p, cg_pcre2_syntax::subset::ncap(ps) as int)
    &&& p.captures as int == cg_pcre2_syntax::subset::ncap(ps)
    &&& p.names@.len() == 0
    &&& p.utf == (options.options & crate::options::UTF != 0)
    &&& p.ucp == (options.options & crate::options::UCP != 0)
    &&& p.newline as u32 == options.newline
    &&& p.bsr == crate::compile::subset::bsr_of(options.bsr)
    &&& p.compile_options == options.options
    &&& p.extra_options == options.extra_options & !crate::options::CG_PCRE2_EXTRA_NO_LINEAR
    &&& p.tables@ == tables@
}

/// The program of the code `cd` of the possessed elements `ps`, read
/// through: [`finish`]ed, `Match` last, its settings the options'.
fn gseal<U: CodeUnit>(
    cd: Code<U>,
    options: &crate::options::CompileOptions,
    tables: crate::tables::Tables,
    newline: crate::vm::Newline,
    Ghost(ps): Ghost<Seq<GTok>>,
) -> (r: crate::vm::Program<U>)
    requires
        ({
            let es = crate::compile::gseq::wrap(ps);
            &&& cd.insts@ == crate::compile::gseq::gprog(ps)
            &&& values_of(cd.literals@) == glits(es, es.len() as int)
            &&& class_sets(cd.classes@) == gcls(es, es.len() as int)
            &&& forall|j: int| 0 <= j < cd.classes@.len() ==> plain_class(#[trigger] cd.classes@[j])
            &&& cd.caps as int == cg_pcre2_syntax::subset::ncap(ps)
        }),
        newline as u32 == options.newline,
    ensures
        gprogram(&r, ps, options, tables),
{
    let caps = cd.caps;
    let mut prog = crate::vm::Program::new(cd.insts, caps);
    prog.literals = cd.literals;
    prog.classes = cd.classes;
    prog.regs = caps;
    prog.utf = options.options & crate::options::UTF != 0;
    prog.ucp = options.options & crate::options::UCP != 0;
    prog.newline = newline;
    prog.bsr = if options.bsr == 2 {
        crate::vm::Bsr::AnyCrLf
    } else {
        crate::vm::Bsr::Unicode
    };
    prog.compile_options = options.options;
    prog.extra_options = options.extra_options & !crate::options::CG_PCRE2_EXTRA_NO_LINEAR;
    prog.tables = tables;
    prog
}

/// The code at the end of a pattern read through, the outer group's `)`
/// element `k`, the last: its run emitted, its holes filled, `Match`.
fn end_code<U: CodeUnit>(
    cd: &mut Code<U>,
    Ghost(ps): Ghost<Seq<GTok>>,
    Ghost(k): Ghost<int>,
    Ghost(lay): Ghost<Lay>,
) -> (r: bool)
    requires
        code_at(*old(cd), crate::compile::gseq::wrap(ps), k, lay.0, lay.1, lay.2, lay.3),
        k == ps.len() + 1,
    ensures
        r ==> {
            let es = crate::compile::gseq::wrap(ps);
            &&& final(cd).insts@ == crate::compile::gseq::gprog(ps)
            &&& values_of(final(cd).literals@) == glits(es, es.len() as int)
            &&& class_sets(final(cd).classes@) == gcls(es, es.len() as int)
            &&& forall|j: int| 0 <= j < final(cd).classes@.len() ==> plain_class(#[trigger] final(cd).classes@[j])
            &&& final(cd).caps as int == cg_pcre2_syntax::subset::ncap(ps)
        },
{
    let ghost es = crate::compile::gseq::wrap(ps);
    proof {
        assert(es[k] == GTok::Close(false));
        assert(es[0] == GTok::Open(false));
    }
    if !flush(cd, Ghost(es), Ghost(k), Ghost(lay.0), Ghost(lay.1), Ghost(lay.2), Ghost(lay.3)) {
        return false;
    }
    if cd.frames.len() != 1 {
        return false;
    }
    proof {
        super::grp_layout::lemma_comp_last(es);
        super::grp_layout::lemma_gnr_wrap(ps, ps.len() as int);
        assert(ps.subrange(0, ps.len() as int) =~= ps);
        assert(!crate::compile::gseq::lit_start(es, k));
        assert(glits(es, k + 1) =~= glits(es, k));
        assert(gcls(es, k + 1) =~= gcls(es, k));
    }
    finish(cd, Ghost(es), Ghost(k), Ghost(lay.0), Ghost(lay.1), Ghost(lay.2))
}

// ---- The emit ----

/// The grouped direct emit of `pattern` under `options`, with `tables`:
/// a pattern of alternatives and groups (`engine::gseq_accepted`)
/// compiled to the IR path's program ([`gprogram`] of its elements, each
/// repeat auto-possessification chooses possessive), with its lead and
/// start bitmap. The pattern is read once, an element at a time
/// ([`read_el`]); as each is read the common parts take it (the gate, the
/// budget, the clean units, a repeat's mode, the start bits, the lead)
/// and its code is emitted ([`step_code`]). `None` leaves the pattern to
/// the IR path: one outside the subset, a sequence of pieces (the
/// sequence emitter's), or a pattern any part or step declines.
// The ghost layout `l2` is read only by the erased proof.
#[allow(clippy::type_complexity, unused_variables)]
pub(crate) fn compile<U: CodeUnit>(
    pattern: &[U],
    options: &crate::options::CompileOptions,
    tables: crate::tables::Tables,
) -> (r: Option<(crate::vm::Program<U>, crate::driver::Lead, Option<[u8; 32]>)>)
    ensures
        r matches Some((p, l, b)) ==> {
            let ts = cg_pcre2_syntax::subset::pat_gtoks(pattern@, 0, options.options);
            &&& crate::engine::gseq_accepted(pattern@, options)
            &&& gprogram(&p, crate::compile::gseq::gpossessed(ts, super::possess_opts(options)), options, tables)
            &&& super::run_lead(super::grp_common::glead_chars(ts), l)
            &&& crate::analysis::study::bitmap_is(b, None, crate::analysis::study::bits::gmap(ts, options))
            &&& crate::vm::verify::wf(&p)
            &&& crate::vm::verify::pos_regs_fit(&p)
        },
{
    if U::WIDTH != cg_pcre2_syntax::Width::W8 || !super::takes_options(options) || !super::passes_checks(options)
        || pattern.len() > options.max_pattern_length || options.tables.is_some() || super::has_pre(pattern)
        || group_repeat(pattern)
    {
        return None;
    }
    let newline = crate::vm::Newline::from_pcre2(options.newline)?;
    let c = options.options;
    let fl = Fl {
        caseless: c & opt::CASELESS != 0,
        dotall: c & opt::DOTALL != 0,
        endonly: c & opt::DOLLAR_ENDONLY != 0,
        ungreedy: c & opt::UNGREEDY != 0,
        nac: c & opt::NO_AUTO_CAPTURE != 0,
        dg: c & opt::CASELESS != 0 || c & opt::UCP != 0,
        on: c & crate::options::NO_AUTO_POSSESS == 0 && options.optimization_flags & crate::options::OPTIM_AUTO_POSSESS != 0,
        lim: options.parens_nest_limit,
    };
    let mut em = em_start::<U>(&fl, options, Ghost(pattern@))?;
    let mut j: usize = 0;
    let ghost mut t: int = 0;
    let ghost mut lay: Lay = (seq![0int], seq![0int], Seq::empty(), 1int);
    loop
        invariant
            em_at(em, pattern@, options, fl, j as int, t, lay),
            fl_ok(fl, options),
            pre_ok(pattern@, options),
            newline as u32 == options.newline,
        ensures
            super::grp_common::end_at(pattern@, j as int, options.options),
        j == pattern@.len() || cg_pcre2_syntax::subset::cmt_at(pattern@, j as int),
            forall|x: int| j <= x < pattern@.len() ==> #[trigger] super::grp_common::ok_unit(pattern@, x, fl.caseless, fl.dg),
        decreases pattern@.len() - j,
    {
        match em_step(pattern, &mut em, &fl, options, j, Ghost(t), Ghost(lay)) {
            None => return None,
            Some(None) => break,
            Some(Some((nx, l2))) => {
                j = nx;
                proof {
                    t = t + 1;
                    lay = l2@;
                }
            },
        }
    }
    em_end(pattern, em, &fl, options, tables, newline, j, Ghost(t), Ghost(lay))
}

/// A unit the emit declines when it reads it: a `)` followed by `*`, `+`
/// or `{` (a repeated group), a `{` (a counted repeat), a `$` that is not
/// the last unit, or a `\` before a letter other than `d` and `x` (`\s`,
/// `\w`, `\b`, ...). Found by a scan of the units, so such a pattern costs
/// no element reads, frames or tables before the IR path takes it. The
/// scan passes over an escaped unit and over a class's units (a `[` to
/// the next `]`) but for the `)` rule, which counts a `)` inside a class
/// or escaped too, and so leaves to the IR path a pattern the emit could
/// take.
// Comparisons, not `RangeInclusive::contains`: vstd states it only through `contains_spec`.
#[allow(clippy::manual_range_contains)]
fn group_repeat<U: CodeUnit>(pattern: &[U]) -> bool {
    let n = pattern.len();
    let mut i = 0;
    let mut cls = false;
    while i < n
        invariant
            n == pattern@.len(),
        decreases n - i,
    {
        let v = pattern[i].value();
        if i > 0 && (v == 0x2a || v == 0x2b || v == 0x7b) && pattern[i - 1].value() == 0x29 {
            return true;
        }
        if cls {
            cls = v != 0x5d;
        } else if v == 0x5b {
            cls = true;
        } else if v == 0x7b || (v == 0x24 && i + 1 < n) {
            return true;
        } else if v == 0x5c && i + 1 < n {
            let e = pattern[i + 1].value();
            if ((0x41 <= e && e <= 0x5a) || (0x61 <= e && e <= 0x7a)) && e != 0x64 && e != 0x78 {
                return true;
            }
            // The escaped unit is no `{`, `$` or class.
            i += 1;
        }
        i += 1;
    }
    false
}

/// The compile options the emit reads as it goes.
pub(super) struct Fl {
    pub(super) caseless: bool,
    pub(super) dotall: bool,
    pub(super) endonly: bool,
    pub(super) ungreedy: bool,
    pub(super) nac: bool,
    pub(super) dg: bool,
    pub(super) on: bool,
    pub(super) lim: u32,
}

/// `fl` is what `options` says: `dg` declines `\d` (under `CASELESS` or
/// UCP), `on` is auto-possessification, `lim` the nesting limit.
pub(super) open spec fn fl_ok(fl: Fl, options: &crate::options::CompileOptions) -> bool {
    let c = options.options;
    &&& fl.caseless == (c & opt::CASELESS != 0)
    &&& fl.dotall == (c & opt::DOTALL != 0)
    &&& fl.endonly == (c & opt::DOLLAR_ENDONLY != 0)
    &&& fl.ungreedy == (c & opt::UNGREEDY != 0)
    &&& fl.nac == (c & opt::NO_AUTO_CAPTURE != 0)
    &&& fl.dg == (c & opt::CASELESS != 0 || c & opt::UCP != 0)
    &&& fl.on == super::possess_opts(options)
    &&& fl.lim == options.parens_nest_limit
}

/// What [`compile`] checks before it reads the pattern `p`: the settings
/// of `engine::gseq_accepted` it does not read off the elements, and no
/// `(?i)`.
pub(super) open spec fn pre_ok<U: CodeUnit>(p: Seq<U>, options: &crate::options::CompileOptions) -> bool {
    &&& U::WIDTH == cg_pcre2_syntax::Width::W8
    &&& cg_pcre2_syntax::subset::seq_options(options.options, options.extra_options & !crate::options::CG_PCRE2_EXTRA_NO_LINEAR)
    &&& cg_pcre2_syntax::subset::seq_checks(
        options.options,
        options.extra_options & !crate::options::CG_PCRE2_EXTRA_NO_LINEAR,
        options.newline,
    )
    &&& p.len() <= options.max_pattern_length
    &&& options.tables is None
    &&& !cg_pcre2_syntax::subset::opt_pre(p)
}

/// The emit's state: the common parts, the code, and whether every
/// element so far is a piece at its own position, no `\` there (a pattern
/// of pieces alone is the sequence emitter's).
pub(super) struct Em<U> {
    pub(super) gate: Gate,
    pub(super) fold: Fold,
    pub(super) lead: LeadRun,
    pub(super) budget: Budget,
    pub(super) cd: Code<U>,
    pub(super) pieces: bool,
}

/// The emit after the first `t` elements of `p`, read to `j`: each part
/// at them, its units clean, `pieces` as long as a sequence of pieces
/// lasts, and the code the completion's ([`code_at`] at element `t + 1` of
/// the possessed elements in the outer group).
pub(super) open spec fn em_at<U: CodeUnit>(
    em: Em<U>,
    p: Seq<U>,
    options: &crate::options::CompileOptions,
    fl: Fl,
    j: int,
    t: int,
    lay: Lay,
) -> bool {
    let c = options.options;
    let ts = cg_pcre2_syntax::subset::pat_gtoks(p, 0, c);
    &&& 0 <= j <= p.len()
    &&& super::grp_common::at_el(p, c, j, t + 1)
    &&& super::grp_common::gate_at(em.gate, p, c, j, t, fl.lim as int)
    &&& em.gate.anc == (c & opt::MULTILINE == 0 && options.newline != 6)
    &&& super::grp_common::budget_at(em.budget, ts, t)
    &&& em.budget.nr == 0 || 4 * (2 * em.budget.e + 1) * em.budget.nr < 1000
    &&& t + 1 < crate::compile::subset::GSEQ_MAX
    &&& super::grp_common::fold_at(em.fold, p, t, options)
    &&& super::grp_common::lead_run_at(em.lead, p, c, t)
    &&& super::grp_common::clean(p, j, fl.caseless, fl.dg)
    &&& cg_pcre2_syntax::subset::rseq_from(p, 0) ==> em.pieces && cg_pcre2_syntax::subset::rseq_from(p, j)
    &&& code_at(em.cd, crate::compile::gseq::wrap(crate::compile::gseq::gpossessed(ts, fl.on)), t + 1, lay.0, lay.1, lay.2, lay.3)
    &&& super::grp_wf::gpieces(crate::compile::gseq::wrap(crate::compile::gseq::gpossessed(ts, fl.on)), t + 1)
}

/// Element `k` of the possessed elements `es` read as `el`: a piece read
/// is a piece of a sequence, and any other element is no piece.
proof fn lemma_gpieces_next<U: CodeUnit>(
    es: Seq<GTok>,
    k: int,
    p: Seq<U>,
    s: int,
    el: El,
    c: u32,
    g: cg_pcre2_syntax::ast::Greed,
)
    requires
        super::grp_wf::gpieces(es, k),
        0 <= k < es.len(),
        !(el is Piece) ==> es[k] == super::grp_common::el_tok(el, c),
        el matches El::Piece(pc) ==> es[k] == GTok::P(super::piece_tok(pc, c, g)) && super::read_ok(p, s, pc, c),
    ensures
        super::grp_wf::gpieces(es, k + 1),
{
    if let El::Piece(pc) = el {
        lemma_piece_piece(p, s, pc, c, g);
    }
    assert forall|i: int| 0 <= i < k + 1 implies (#[trigger] es[i] matches GTok::P(x) ==> crate::compile::subset::tok_piece(x)) by {}
}

/// The read ended at `j`, the pattern's end or a comment: from a comment
/// no sequence of pieces follows, since its `(` starts no piece.
proof fn lemma_not_pieces<U: CodeUnit>(p: Seq<U>, j: int)
    requires
        0 <= j <= p.len(),
        j == p.len() || cg_pcre2_syntax::subset::cmt_at(p, j),
    ensures
        j < p.len() ==> !cg_pcre2_syntax::subset::rseq_from(p, j),
{
    if j < p.len() {
        assert(p[j].spec_value() == 0x28);
        assert(!cg_pcre2_syntax::subset::item_at(p, j));
    }
}

/// A piece read is a piece of a sequence, whatever its greed.
proof fn lemma_piece_piece<U: CodeUnit>(p: Seq<U>, s: int, pc: super::Piece, c: u32, g: cg_pcre2_syntax::ast::Greed)
    requires
        super::read_ok(p, s, pc, c),
    ensures
        crate::compile::subset::tok_piece(super::piece_tok(pc, c, g)),
{
    super::lemma_item_ok(p, s, pc, c);
    let it = super::it_tok(pc.item, c);
    assert(crate::compile::subset::tok_item(it));
    if pc.quant != 0 {
        assert(crate::compile::subset::tok_item(cg_pcre2_syntax::subset::rep_tok(it, c)));
    }
}

/// The emit before any element is read: the outer group open.
// `fl` is read only by the erased specification and proof.
#[allow(unused_variables)]
fn em_start<U: CodeUnit>(fl: &Fl, options: &crate::options::CompileOptions, Ghost(p): Ghost<Seq<U>>) -> (r: Option<Em<U>>)
    requires
        fl_ok(*fl, options),
    ensures
        r matches Some(em) ==> em_at(em, p, options, *fl, 0, 0, (seq![0int], seq![0int], Seq::empty(), 1int)),
{
    let c = options.options;
    let so = options.optimization_flags & crate::options::OPTIM_START_OPTIMIZE != 0 && c & crate::options::NO_START_OPTIMIZE
        == 0;
    let ghost ts = cg_pcre2_syntax::subset::pat_gtoks(p, 0, c);
    let gate = Gate::new(c & opt::MULTILINE == 0 && options.newline != 6);
    let fold = Fold::start(so)?;
    let lead = LeadRun::new();
    let budget = Budget::new(Ghost(ts));
    let mut cd = Code {
        insts: Vec::new(),
        literals: Vec::new(),
        classes: Vec::new(),
        frames: Vec::new(),
        holes: Vec::new(),
        caps: 0,
        run: 0,
        run_ch: 0,
        run_first: None,
        run_units: Vec::new(),
    };
    if try_push(&mut cd.frames, Frame { open: 0, cap: false, reg: 0, bar: false, last_jump: 0, holes: 0 }).is_err() {
        return None;
    }
    proof {
        let es = crate::compile::gseq::wrap(crate::compile::gseq::gpossessed(ts, fl.on));
        super::grp_common::lemma_gate_start(gate, p, c, fl.lim as int);
        super::grp_common::lemma_fold_start(fold, p, options);
        super::grp_common::lemma_lead_run_start(lead, p, c);
        super::grp_common::lemma_at_start(p, c);
        lemma_code_start(cd, es);
        assert(es[0] == GTok::Open(false));
    }
    Some(Em { gate, fold, lead, budget, cd, pieces: true })
}

/// One element more read, at `j`, the first `t` read: `Some(None)` at the
/// end of the pattern, the emit as it was; `Some(Some(nx))` with the
/// element taken by every part and its code emitted, the next element at
/// `nx`; `None` where a part or a step declines it.
// `options` is read only by the erased ghost arguments.
#[allow(clippy::type_complexity, unused_variables)]
#[verifier::spinoff_prover]
fn em_step<U: CodeUnit>(
    pattern: &[U],
    em: &mut Em<U>,
    fl: &Fl,
    options: &crate::options::CompileOptions,
    j: usize,
    Ghost(t): Ghost<int>,
    Ghost(lay): Ghost<Lay>,
) -> (r: Option<Option<(usize, Ghost<Lay>)>>)
    requires
        em_at(*old(em), pattern@, options, *fl, j as int, t, lay),
        fl_ok(*fl, options),
    ensures
        r matches Some(None) ==> {
            &&& em_at(*final(em), pattern@, options, *fl, j as int, t, lay)
            &&& super::grp_common::end_at(pattern@, j as int, options.options)
            &&& (j == pattern@.len() || cg_pcre2_syntax::subset::cmt_at(pattern@, j as int))
            &&& forall|x: int| j <= x < pattern@.len() ==> #[trigger] super::grp_common::ok_unit(pattern@, x, fl.caseless, fl.dg)
        },
        r matches Some(Some((nx, l2))) ==> j < nx && em_at(*final(em), pattern@, options, *fl, nx as int, t + 1, l2@),
{
    let ghost c = options.options;
    let ghost p = pattern@;
    let ghost ts = cg_pcre2_syntax::subset::pat_gtoks(p, 0, c);
    let ghost es = crate::compile::gseq::wrap(crate::compile::gseq::gpossessed(ts, fl.on));
    let rd = read_el(pattern, j, fl.caseless, fl.dg, Ghost(c))?;
    let (el, s, nx) = match rd {
        Read::End => return Some(None),
        Read::El(el, s, nx) => (el, s, nx),
    };
    proof {
        super::grp_common::lemma_at_next(p, c, j as int, t + 1, super::grp_common::el_tok(el, c), nx as int);
        lemma_el_at(ts, fl.on, t, el, c);
    }
    let top = em.gate.depth() == 0;
    if !em.gate.step::<U>(&el, fl.lim, fl.nac, fl.ungreedy, Ghost(p), Ghost(c), Ghost(j as int), Ghost(s as int), Ghost(nx as int), Ghost(t)) {
        return None;
    }
    if !em.budget.count(&el, Ghost(ts), Ghost(t), Ghost(c)) || em.budget.e >= crate::compile::subset::GSEQ_MAX - 1 {
        return None;
    }
    let mut mode = crate::vm::RepeatMode::Greedy;
    let ghost mut g = cg_pcre2_syntax::ast::Greed::Greedy;
    if let El::Piece(pc) = &el {
        proof {
            g = pgreed(*pc, ts, fl.on, t, c);
        }
        if pc.quant != 0 {
            mode = grep_mode(pattern, pc, fl.on, fl.ungreedy, fl.caseless, Ghost(t), Ghost(c))?;
        }
    }
    let (ok, lay2) = step_code(
        Ghost(pattern@),
        &mut em.cd,
        &el,
        mode,
        fl.caseless,
        fl.dotall,
        fl.endonly,
        Ghost(c),
        Ghost(g),
        Ghost(s as int),
        Ghost(es),
        Ghost(t + 1),
        Ghost(lay),
    );
    if !ok {
        return None;
    }
    if !em.fold.step_el::<U>(&el, fl.caseless, Ghost(p), Ghost(t), Ghost(options)) {
        return None;
    }
    em.lead.step_el::<U>(&el, top, fl.caseless, Ghost(p), Ghost(t), Ghost(c));
    let item = match &el {
        El::Piece(_) => s == j && pattern[s].value() != 0x5c,
        _ => false,
    };
    proof {
        lemma_pieces_step(p, c, j as int, el, s as int, nx as int, item);
        super::grp_common::lemma_clean_more(p, j as int, nx as int, fl.caseless, fl.dg);
        lemma_gpieces_next(es, t + 1, p, s as int, el, c, g);
    }
    em.pieces = em.pieces && item;
    Some(Some((nx, lay2)))
}

/// The end of the pattern, read at `j` after `t` elements: the gate's
/// end, the code's ([`end_code`]), the program ([`gseal`]), the start
/// bitmap and the lead. `None` when the gate declines, a group is open,
/// or every element was a piece.
// `fl` is read only by the erased specification and proof.
#[allow(clippy::too_many_arguments, clippy::type_complexity, unused_variables)]
fn em_end<U: CodeUnit>(
    pattern: &[U],
    em: Em<U>,
    fl: &Fl,
    options: &crate::options::CompileOptions,
    tables: crate::tables::Tables,
    newline: crate::vm::Newline,
    j: usize,
    Ghost(t): Ghost<int>,
    Ghost(lay): Ghost<Lay>,
) -> (r: Option<(crate::vm::Program<U>, crate::driver::Lead, Option<[u8; 32]>)>)
    requires
        em_at(em, pattern@, options, *fl, j as int, t, lay),
        fl_ok(*fl, options),
        pre_ok(pattern@, options),
        newline as u32 == options.newline,
        super::grp_common::end_at(pattern@, j as int, options.options),
        j == pattern@.len() || cg_pcre2_syntax::subset::cmt_at(pattern@, j as int),
        forall|x: int| j <= x < pattern@.len() ==> #[trigger] super::grp_common::ok_unit(pattern@, x, fl.caseless, fl.dg),
    ensures
        r matches Some((p, l, b)) ==> {
            let ts = cg_pcre2_syntax::subset::pat_gtoks(pattern@, 0, options.options);
            &&& crate::engine::gseq_accepted(pattern@, options)
            &&& gprogram(&p, crate::compile::gseq::gpossessed(ts, super::possess_opts(options)), options, tables)
            &&& super::run_lead(super::grp_common::glead_chars(ts), l)
            &&& crate::analysis::study::bitmap_is(b, None, crate::analysis::study::bits::gmap(ts, options))
            &&& crate::vm::verify::wf(&p)
            &&& crate::vm::verify::pos_regs_fit(&p)
        },
{
    let ghost c = options.options;
    let ghost p = pattern@;
    let ghost ts = cg_pcre2_syntax::subset::pat_gtoks(p, 0, c);
    let ghost ps = crate::compile::gseq::gpossessed(ts, fl.on);
    let gate = em.gate;
    let mut fold = em.fold;
    let lead = em.lead;
    let ghost budget = em.budget;
    let mut cd = em.cd;
    let pieces = em.pieces;
    proof {
        super::grp_common::lemma_at_end(p, c, j as int, t + 1);
    }
    if !gate.done::<U>(Ghost(p), Ghost(c), Ghost(j as int), Ghost(t), Ghost(fl.lim as int)) || (pieces && j == pattern.len()) {
        return None;
    }
    if !end_code(&mut cd, Ghost(ps), Ghost(t + 1), Ghost(lay)) {
        return None;
    }
    let prog = gseal(cd, options, tables, newline, Ghost(ps));
    let bitmap = fold.finish::<U>(Ghost(p), Ghost(options));
    proof {
        super::grp_common::lemma_lead_run_end(lead, p, c);
        super::grp_common::lemma_clean_more(p, j as int, p.len() as int, fl.caseless, fl.dg);
        super::grp_common::lemma_clean_case_ok(p, c, fl.caseless, fl.dg);
        super::grp_common::lemma_budget_end(budget, ts);
        // Not a sequence of pieces: `pieces` is false, or the read ended
        // at a comment, whose `(` starts no piece; and no `(?i)`.
        lemma_not_pieces(p, j as int);
        assert(!cg_pcre2_syntax::subset::rseq_from(p, 0));
        assert(cg_pcre2_syntax::subset::pre_len(p) == 0);
        // The program is well formed: its pieces are pieces, its groups
        // the gate's.
        let es = crate::compile::gseq::wrap(ps);
        assert(es[t + 1] == GTok::Close(false));
        assert forall|i: int| 0 <= i < es.len() implies (#[trigger] es[i] matches GTok::P(x) ==> crate::compile::subset::tok_piece(
            x,
        )) by {}
        assert(ts.subrange(0, t) =~= ts);
        crate::compile::gseq::lemma_gpossessed_ncap(ts, fl.on);
        super::grp_wf::lemma_gprog_wf(&prog, ps, options, tables);
    }
    Some((prog, lead.lead, bitmap))
}

/// An element read at `j` to `nx`, from `s` past any comments: when the
/// pieces from `j` on make a sequence of them (`rseq_from`), it is a
/// piece at `j` itself, no `\` there (`item`), and the rest are a
/// sequence of pieces from `nx` on.
proof fn lemma_pieces_step<U: CodeUnit>(p: Seq<U>, c: u32, j: int, el: super::grp_common::El, s: int, nx: int, item: bool)
    requires
        super::grp_common::read_at(p, j, el, s, nx, c),
        s == j || cg_pcre2_syntax::subset::cmt_at(p, j),
        el matches super::grp_common::El::Piece(pc) ==> nx == pc.next,
        !(el is Piece) ==> !cg_pcre2_syntax::subset::item_at(p, s),
        item == (el is Piece && s == j && p[s].spec_value() != 0x5c),
    ensures
        cg_pcre2_syntax::subset::rseq_from(p, j) ==> item && cg_pcre2_syntax::subset::rseq_from(p, nx),
{
    if cg_pcre2_syntax::subset::rseq_from(p, j) {
        assert(j < p.len());
        assert(cg_pcre2_syntax::subset::item_at(p, j));
        if s != j {
            assert(p[j].spec_value() == 0x28);
        }
        assert(s == j);
        assert(el is Piece);
        assert(p[s].spec_value() != 0x5c);
        assert(nx == j + cg_pcre2_syntax::subset::piece_len(p, j));
    }
}

} // verus!
