//! Group lookarounds in UTF mode for the backtracking JIT (BT-lbu, #1826).
//!
//! The read-set bridge (`btutf::lemma_run_view`) carries the code's run of
//! `nonutf(p)` to the UTF program `p` itself. A group's step
//! (`vm::spec::group_step`) reads no unit: it pushes or cuts marks and
//! moves the position by a lookbehind's length or back to a mark's place.
//! So where both programs run the same lookarounds as groups, their steps
//! are the same ([`lemma_group_same`]), and the reads of a run through
//! one are the reads of where it goes (`btutf::reads_grp`).
//!
//! `vm::spec::look_g_at` reads the mode in one place, a lookbehind's arm:
//! outside UTF mode any lookbehind of one length is a group, in it one of
//! at most `btlookn::LOOKN_MAX` (32) characters
//! (`vm::spec_lbu::behind_ok`, VS-lbu, VS-lbu-c). [`anchors_okg`]
//! is what the bridge asks of a UTF program: `btutf::anchors_okl` but
//! that a lookaround is a one-step one the bridge carries
//! (`btutf::look1_utf_at`) or a group in `p` itself, so that no
//! lookaround is a group in `nonutf(p)` alone ([`lemma_look_g_same`]).
//! Lookahead groups and lookbehinds of one length (`(?<!^)ETA`,
//! `(?<=(.))X`) are such groups. A lookbehind of a length above zero
//! walks back by characters in UTF mode (`vm::spec_lbu::behind_u`) and by
//! units in `nonutf(p)`; the two are the same step where the units
//! walked back are below 0x80 (`spec_lbu::lemma_behind_u_ascii`), which
//! the read set carries ([`grp_back`], the wide guard's reads; BT-lbu-c,
//! #1826 slice C). An atomic group's step reads no unit and keeps the
//! position, the same in both modes (BT-atomic-u, #1935).

use vstd::prelude::*;

#[cfg(verus_keep_ghost)]
use super::btsim::{nl_unit, nonutf, reads_nl};
#[cfg(verus_keep_ghost)]
use super::btutf::{
    anchors_okl, frame_ok, frames_ok, look1_utf_at, places_ge, places_le, ref_ok_u,
};
#[cfg(verus_keep_ghost)]
use crate::vm::prog::{Inst, LookKind, Program};
#[cfg(verus_keep_ghost)]
use crate::vm::spec::{
    AttemptView, ChoiceC, Config, GroupNext, MarkKind, group_step, look_g_at, look1_at, mark_neg,
    snap, top_mark,
};
#[cfg(verus_keep_ghost)]
use cg_pcre2_syntax::units::CodeUnit;

verus! {

/// What the read-set bridge asks of a UTF program with group lookarounds
/// (BT-lbu): every anchor that reads the newline convention reads one of
/// a single unit, every lookaround is a one-step one the bridge carries
/// ([`look1_utf_at`]) or a group in `p`'s own mode ([`look_g_at`]; a
/// lookbehind's walk back by characters is bridged by [`grp_back`],
/// BT-lbu-c), and only the caseless backreferences [`ref_ok_u`] admits:
/// [`anchors_okl`] with groups, atomic ones too (BT-atomic-u).
pub(crate) open spec fn anchors_okg<U: CodeUnit>(p: Program<U>) -> bool {
    forall|k: int|
        0 <= k < p.insts@.len() ==> (#[trigger] p.insts@[k] matches Inst::Assert(a) ==> (reads_nl(a) ==> nl_unit(
            p.newline,
        ) < 256)) && (p.insts@[k] is LookStart ==> look1_utf_at(p, k) || look_g_at(p, k)
           ) && ref_ok_u(p, p.insts@[k])
}

/// A program of [`anchors_okl`] is one of [`anchors_okg`].
pub(crate) proof fn lemma_okl_okg<U: CodeUnit>(p: Program<U>)
    requires
        anchors_okl(p),
    ensures
        anchors_okg(p),
{
}

/// A one-step lookaround of a program of [`anchors_okg`] is one the
/// bridge carries: a group is none ([`look_g_at`]).
pub(crate) proof fn lemma_okg_look1<U: CodeUnit>(p: Program<U>, k: int)
    requires
        anchors_okg(p),
        0 <= k < p.insts@.len(),
        p.insts@[k] is LookStart,
        look1_at(p, k),
    ensures
        look1_utf_at(p, k),
{
    assert(!look_g_at(p, k));
}

/// In a program of [`anchors_okg`], a lookaround is a group in `p` just
/// when it is one in `nonutf(p)`: the mode only narrows a lookbehind's
/// arm, and a lookaround a group in `nonutf(p)` alone is no one-step one
/// either, which [`anchors_okg`] leaves out.
pub(crate) proof fn lemma_look_g_same<U: CodeUnit>(p: Program<U>, k: int)
    requires
        anchors_okg(p),
    ensures
        look_g_at(p, k) == look_g_at(nonutf(p), k),
{
    let q = nonutf(p);
    assert(q.insts == p.insts);
    if 0 <= k < p.insts@.len() && p.insts@[k] is LookStart {
        assert(look1_at(q, k) == look1_at(p, k));
        if !look_g_at(p, k) {
            assert(look1_utf_at(p, k));
        }
    }
}

/// Where a lookbehind group's start goes into its body, the units it
/// walks back over are inside the window and below 0x80 (BT-lbu-c): what
/// the code's wide guard checks (`btsim::gwide`), and what
/// `btutf::reads_grp` keeps, so that in UTF mode the walk back by
/// characters (`vm::spec_lbu::behind_u`) is the walk back by units
/// ([`lemma_group_same`]). The range's bounds outside the quantifier
/// ([`units_ascii`]), so that a cut window keeps it (`btcut`).
pub(crate) open spec fn grp_back(q: Program<u8>, v: AttemptView<u8>, c: Config) -> bool {
    match q.insts@[c.pc] {
        Inst::LookStart { look, .. } => match look.kind {
            LookKind::Behind { max, .. } => c.pos - v.floor >= max as int ==> 0 <= c.pos - max as int && c.pos
                <= v.s.len() && units_ascii(v.s, c.pos - max as int, c.pos),
            _ => true,
        },
        _ => true,
    }
}

/// Every unit of `s` from `lo` to before `hi` is below 0x80.
pub(crate) open spec fn units_ascii(s: Seq<u8>, lo: int, hi: int) -> bool {
    forall|j: int| lo <= j < hi ==> (#[trigger] s[j]) < 0x80
}


/// The group steps of a program of [`anchors_okg`] and of `nonutf(p)` are
/// the same: [`group_step`] reads the program only through its
/// instructions and [`look_g_at`] ([`lemma_look_g_same`]), at the step's
/// instruction and at the topmost mark's; and in UTF mode a lookbehind's
/// walk back by characters (`vm::spec_lbu::behind_u`) is one by units
/// where they are below 0x80 ([`grp_back`]) or too few above the floor
/// (BT-lbu-c).
pub(crate) proof fn lemma_group_same(p: Program<u8>, v: AttemptView<u8>, c: Config, stack: Seq<ChoiceC>)
    requires
        anchors_okg(p),
        0 <= c.pc < p.insts@.len(),
        0 <= v.floor <= c.pos,
        look_g_at(p, c.pc) ==> grp_back(nonutf(p), v, c),
    ensures
        group_step(nonutf(p), v, c, stack) == group_step(p, v, c, stack),
{
    let q = nonutf(p);
    assert(q.insts == p.insts);
    lemma_look_g_same(p, c.pc);
    let i = top_mark(stack, true);
    if 0 <= i < stack.len() {
        if let ChoiceC::Mark(m, _) = stack[i] {
            lemma_look_g_same(p, m.pc);
            assert(mark_neg(q, m, MarkKind::Look) == mark_neg(p, m, MarkKind::Look));
        }
    }
    if let Inst::LookStart { look, end, .. } = p.insts@[c.pc] {
        if let LookKind::Behind { max, .. } = look.kind {
            if p.utf && max > 0 && look_g_at(p, c.pc) {
                // BT-lbu-c: the walk back by characters.
                let m = max as int;
                if c.pos - v.floor >= m {
                    assert(units_ascii(v.s, c.pos - m, c.pos));
                    assert(v.s[c.pos - 1] < 0x80);
                    assert forall|j: int| c.pos - m <= j < c.pos implies (#[trigger] v.s[j]).spec_value() < 0x80 by {
                        assert(v.s[j] < 0x80);
                    }
                    crate::vm::spec_lbu::lemma_behind_u_ascii(p, v, c, stack, max, look.negated, end as int);
                } else {
                    crate::vm::spec_lbu::lemma_behind_u_short(p, v, c, stack, max, look.negated, end as int);
                }
            }
        }
    }
}

/// A group's step keeps the places at or past `m`, at most the floor
/// (`btutf::places_ge`), and the frames (`btutf::frames_ok`): a mark it
/// pushes snapshots the configuration, a lookbehind's body starts at or
/// past the floor, a lookaround's end goes on at its mark's place, and a
/// cut keeps a prefix of the stack.
pub(crate) proof fn lemma_group_ge<U: CodeUnit>(
    p: Program<U>,
    q: Program<u8>,
    v: AttemptView<U>,
    s: Seq<u8>,
    c: Config,
    stack: Seq<ChoiceC>,
    m: int,
)
    requires
        places_ge(p, c, stack, m),
        frames_ok(q, s, stack),
        m <= v.floor,
        0 <= c.pc < p.insts@.len(),
    ensures
        group_step(p, v, c, stack) matches GroupNext::Go(n, st) ==> places_ge(p, n, st, m) && frames_ok(q, s, st),
        group_step(p, v, c, stack) matches GroupNext::Back(st) ==> places_ge(p, c, st, m) && frames_ok(q, s, st),
{
    match p.insts@[c.pc] {
        Inst::LookStart { look, end, .. } => if let LookKind::Behind { max, .. } = look.kind {
            // VS-lbu-c: where the UTF walk back goes.
            crate::vm::spec_lbu::lemma_behind_u_places(p, v, c, stack, max, look.negated, end as int);
        },
        _ => {},
    }
    match p.insts@[c.pc] {
        Inst::AtomicStart | Inst::LookStart { .. } => {
            let kind = if p.insts@[c.pc] is AtomicStart {
                MarkKind::Atomic
            } else {
                MarkKind::Look
            };
            let st = stack.push(ChoiceC::Mark(c, kind));
            assert forall|j: int| 0 <= j < st.len() implies snap(#[trigger] st[j]).pos >= m && (st[j] matches ChoiceC::Rep(
                x,
                aux,
            ) ==> (super::btutf::greedy_at(p, x.pc) ==> aux >= m)) && frame_ok(q, s, st[j]) by {
                if j < stack.len() {
                    assert(st[j] == stack[j]);
                }
            }
        },
        Inst::AtomicEnd => {
            let i = top_mark(stack, false);
            crate::vm::spec::lemma_top_mark(stack, false);
            if 0 <= i {
                lemma_cut_ge(p, q, s, stack, i, m);
            }
        },
        Inst::LookEnd => {
            let i = top_mark(stack, true);
            crate::vm::spec::lemma_top_mark(stack, true);
            if 0 <= i < stack.len() {
                lemma_cut_ge(p, q, s, stack, i, m);
                assert(snap(stack[i]).pos >= m);
            }
        },
        _ => {},
    }
}

/// A prefix of a stack keeps its places and frames.
proof fn lemma_cut_ge<U>(p: Program<U>, q: Program<u8>, s: Seq<u8>, stack: Seq<ChoiceC>, i: int, m: int)
    requires
        forall|i: int|
            0 <= i < stack.len() ==> snap(#[trigger] stack[i]).pos >= m && (stack[i] matches ChoiceC::Rep(x, aux) ==> (
            super::btutf::greedy_at(p, x.pc) ==> aux >= m)),
        frames_ok(q, s, stack),
        0 <= i <= stack.len(),
    ensures
        forall|j: int|
            0 <= j < stack.subrange(0, i).len() ==> snap(#[trigger] stack.subrange(0, i)[j]).pos >= m && (stack.subrange(
                0,
                i,
            )[j] matches ChoiceC::Rep(x, aux) ==> (super::btutf::greedy_at(p, x.pc) ==> aux >= m)),
        frames_ok(q, s, stack.subrange(0, i)),
{
    let st = stack.subrange(0, i);
    assert forall|j: int| 0 <= j < st.len() implies #[trigger] st[j] == stack[j] by {}
    assert forall|j: int| 0 <= j < st.len() implies frame_ok(q, s, #[trigger] st[j]) by {
        assert(st[j] == stack[j]);
    }
}

/// `nonutf(p)` of a program of [`anchors_okg`] is one too: the same
/// instructions, newline, tables and options, and the same groups
/// ([`lemma_look_g_same`]).
pub(crate) proof fn lemma_okg_nonutf(p: Program<u8>)
    requires
        anchors_okg(p),
    ensures
        anchors_okg(nonutf(p)),
{
    let q = nonutf(p);
    assert(q.insts == p.insts && q.newline == p.newline && q.literals == p.literals && q.ucp == p.ucp && q.extra_options
        == p.extra_options && q.tables == p.tables);
    assert forall|k: int| 0 <= k < q.insts@.len() implies (#[trigger] q.insts@[k] is LookStart ==> look1_utf_at(q, k)
        || look_g_at(q, k)) && ref_ok_u(q, q.insts@[k]) by {
        lemma_look_g_same(p, k);
        assert(ref_ok_u(p, p.insts@[k]));
        if q.insts@[k] is LookStart && !look_g_at(p, k) {
            assert(look1_utf_at(p, k));
        }
    }
}

/// A group's step keeps the places at most `f` (`btutf::places_le`, the
/// cut, #835): a lookbehind's body starts before its place, and a
/// lookaround's end goes on at its mark's place.
pub(crate) proof fn lemma_group_le<U: CodeUnit>(p: Program<U>, v: AttemptView<U>, c: Config, stack: Seq<ChoiceC>, f: int)
    requires
        places_le(c, stack, f),
        0 <= c.pc < p.insts@.len(),
    ensures
        group_step(p, v, c, stack) matches GroupNext::Go(n, st) ==> places_le(n, st, f),
        group_step(p, v, c, stack) matches GroupNext::Back(st) ==> places_le(c, st, f),
{
    match p.insts@[c.pc] {
        Inst::LookStart { look, end, .. } => if let LookKind::Behind { max, .. } = look.kind {
            // VS-lbu-c: where the UTF walk back goes.
            crate::vm::spec_lbu::lemma_behind_u_places(p, v, c, stack, max, look.negated, end as int);
        },
        _ => {},
    }
    match p.insts@[c.pc] {
        Inst::AtomicStart | Inst::LookStart { .. } => {
            let kind = if p.insts@[c.pc] is AtomicStart {
                MarkKind::Atomic
            } else {
                MarkKind::Look
            };
            let st = stack.push(ChoiceC::Mark(c, kind));
            assert forall|j: int| 0 <= j < st.len() implies snap(#[trigger] st[j]).pos <= f by {
                if j < stack.len() {
                    assert(st[j] == stack[j]);
                }
            }
        },
        Inst::AtomicEnd => {
            let i = top_mark(stack, false);
            crate::vm::spec::lemma_top_mark(stack, false);
            if 0 <= i {
                lemma_cut_le(stack, i, f);
            }
        },
        Inst::LookEnd => {
            let i = top_mark(stack, true);
            crate::vm::spec::lemma_top_mark(stack, true);
            if 0 <= i < stack.len() {
                lemma_cut_le(stack, i, f);
                assert(snap(stack[i]).pos <= f);
            }
        },
        _ => {},
    }
}

/// A prefix of a stack keeps its places at most `f`.
proof fn lemma_cut_le(stack: Seq<ChoiceC>, i: int, f: int)
    requires
        forall|i: int| 0 <= i < stack.len() ==> snap(#[trigger] stack[i]).pos <= f,
        0 <= i <= stack.len(),
    ensures
        forall|j: int| 0 <= j < stack.subrange(0, i).len() ==> snap(#[trigger] stack.subrange(0, i)[j]).pos <= f,
{
    let st = stack.subrange(0, i);
    assert forall|j: int| 0 <= j < st.len() implies snap(#[trigger] st[j]).pos <= f by {
        assert(st[j] == stack[j]);
    }
}

} // verus!
