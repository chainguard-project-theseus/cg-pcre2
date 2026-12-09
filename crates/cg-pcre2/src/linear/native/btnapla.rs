//! BT-napl-accept (#1881, verus/theorems/JIT-LOOK-napl-acc.md): an
//! unnamed `(*ACCEPT)` inside a non-atomic lookaround
//! (`spec_napl::look_n_at`) in native backtracking code, on the state
//! model VS-napl-acc (#2166) gave it (`spec_napl::acc_n`,
//! `spec_napl::accept_n`).
//!
//! The template is `btsim::accept_insns`' for a lookaround, with one
//! word changed in a layout with BT-napl's flag: the scan's bound
//! ([`acc_t`]) is the closed site (`btnapl::csite`) in place of the
//! lookarounds' first site. `spec::accept_step` ends the lookaround at
//! `spec::top_mark`, which stops at a closed marker
//! (`spec_napl::is_closed`), so a closed frame above the lookaround's
//! mark makes the step `Stuck`. The closed site is the last ordinary
//! site, below the marks' (`btsim::marks_ok`: its instruction is a
//! `LookEnd`), so with that bound:
//!
//! - every frame the scan passes over is below the marks' sites and no
//!   closed frame, one `spec::top_mark` passes over too
//!   ([`lemma_site_a`]);
//! - the frame it stops at is checked against the lookaround's site, as
//!   before: a closed frame, an atomic group's mark or any other
//!   lookaround's mark bails, so the VM answers. An atomic group's mark
//!   above the lookaround's, which `spec::top_mark` passes over, bails
//!   too; no program the census counts has one.
//!
//! At the lookaround's mark the code goes on as for a positive group
//! lookaround (`btsim::cend_insns`): the stack cut below the mark, the
//! match start put back, on past the `LookEnd` at the mark's position,
//! which is `spec_napl::accept_n` ([`lemma_acc_look_pos`]).
//!
//! The layout admits it ([`acc_look_ok`], `btsim::accept_ok`'s arm), and
//! `vm::bt::bt_scan` and `btvalidate::layout_base` take a flagged
//! program with `(*ACCEPT)`s when every one is an `spec_napl::acc_n_at`
//! one ([`acc_n_x`]).

use vstd::prelude::*;

#[cfg(verus_keep_ghost)]
use super::btnapl::{csite, csite_ok};
#[cfg(verus_keep_ghost)]
use super::btnative::frame_enc;
#[cfg(verus_keep_ghost)]
use super::btsim::{BtLay, marks_ok, nsites};
use super::btvalidate::BtLayout;
use crate::vm::prog::{Inst, Program};
#[cfg(verus_keep_ghost)]
use crate::vm::spec::{
    ChoiceC, Config, GroupNext, MarkKind, accept_look, look_encl, look_gc_at, passed,
};
#[cfg(verus_keep_ghost)]
use crate::vm::spec_napl::{acc_n, acc_n_at, lone_body, look_n_at};

verus! {

// ---- The layout ----

/// The bound of an `(*ACCEPT)`'s scan inside a lookaround
/// (`btsim::accept_insns`): the lookarounds' first site, or in a layout
/// with BT-napl's flag the closed site, so that the scan stops at a
/// closed frame too.
pub(crate) open spec fn acc_t(l: BtLay) -> int {
    if l.napl {
        csite(l)
    } else {
        l.l0
    }
}

/// The lookaround at `j` an `(*ACCEPT)` inside it ends
/// (`btsim::accept_ok`'s arm): one the state model runs as a group
/// (`spec::look_gc_at`), or in a layout with BT-napl's flag a
/// `spec_napl::look_n_at` one outside UTF mode; with the flag, the
/// closed site's facts ([`acc_t`]).
pub(crate) open spec fn acc_look_ok(p: Program<u8>, l: BtLay, j: int) -> bool {
    &&& look_gc_at(p, j) || (l.napl && !p.utf && look_n_at(p, j))
    &&& l.napl ==> csite_ok(p, l)
}

/// [`acc_t`], computed.
pub(crate) fn acc_t_x(l: &BtLayout) -> (r: u32)
    requires
        l.napl ==> 1 <= l.c0,
    ensures
        r as int == acc_t(l.lay()),
{
    if l.napl {
        l.c0 - 1
    } else {
        l.l0
    }
}

/// [`acc_look_ok`], computed.
pub(crate) fn acc_look_ok_x(p: &Program<u8>, l: &BtLayout, j: usize) -> (r: bool)
    requires
        l.sized(*p),
    ensures
        r == acc_look_ok(*p, l.lay(), j as int),
{
    let g = super::btenc::look_g_x(p, j) || super::btenc::look_c_x(p, j) || (l.napl && !p.utf
        && super::btnapl::look_n_x(p, j));
    g && (!l.napl || super::btnapl::csite_ok_x(p, l))
}

/// [`acc_look_ok`] holds of `btsim::nonutf(p)` (BT-accept-u) when a
/// group lookaround there is one in either mode: a `look_n_at`
/// lookaround's program is outside UTF mode already, and the closed
/// site's facts read the instructions.
pub(crate) proof fn lemma_acc_look_nonutf(p: Program<u8>, l: BtLay, j: int)
    requires
        acc_look_ok(p, l, j),
        look_gc_at(p, j) ==> look_gc_at(super::btsim::nonutf(p), j),
    ensures
        acc_look_ok(super::btsim::nonutf(p), l, j),
{
    let q = super::btsim::nonutf(p);
    assert(q.insts == p.insts);
    if !p.utf {
        assert(q == p);
    }
}

// ---- The admission, computed ----

/// The body of the lookaround at `s`, whose `LookEnd` is at `end`, holds
/// no `LookStart` (`spec_napl::lone_body`).
fn lone_x<U>(p: &Program<U>, s: usize, end: usize) -> (r: bool)
    requires
        s < p.insts@.len(),
        p.insts@[s as int] is LookStart,
        p.insts@[s as int]->end as int == end as int,
        end <= p.insts@.len(),
    ensures
        r == lone_body(*p, s as int),
{
    let mut j = s;
    while j < end
        invariant
            s <= j,
            end <= p.insts@.len(),
            p.insts@[s as int]->end as int == end as int,
            forall|i: int| s < i < j ==> !(#[trigger] p.insts@[i] is LookStart),
        decreases end - j,
    {
        if j > s {
            if let Inst::LookStart { .. } = p.insts[j] {
                assert(p.insts@[j as int] is LookStart);
                return false;
            }
        }
        j += 1;
    }
    true
}

/// The `(*ACCEPT)` at `k` is a `spec_napl::acc_n_at` one: some
/// lookaround encloses it, and each that does is a `look_n_at` one with
/// a lone body.
fn acc_n_at_x<U>(p: &Program<U>, k: usize) -> (r: bool)
    requires
        k < p.insts@.len(),
    ensures
        r == acc_n_at(*p, k as int),
{
    let ghost n = p.insts@.len();
    let mut found = false;
    let mut s = 0;
    while s < k
        invariant
            n == p.insts@.len(),
            k < n,
            s <= k,
            forall|t: int| 0 <= t < s && #[trigger] look_encl(*p, t, k as int) ==> look_n_at(*p, t) && lone_body(*p, t),
            found ==> exists|t: int| #[trigger] look_encl(*p, t, k as int),
            !found ==> forall|t: int| 0 <= t < s ==> !#[trigger] look_encl(*p, t, k as int),
        decreases k - s,
    {
        if let Inst::LookStart { end, .. } = p.insts[s] {
            if k < end as usize {
                assert(look_encl(*p, s as int, k as int));
                if !super::btnapl::look_n_x(p, s) || !lone_x(p, s, end as usize) {
                    return false;
                }
                found = true;
            }
        }
        s += 1;
    }
    assert forall|t: int| #[trigger] look_encl(*p, t, k as int) implies look_n_at(*p, t) && lone_body(*p, t) by {
        assert(t < k);
    }
    if !found {
        assert forall|t: int| !#[trigger] look_encl(*p, t, k as int) by {
            if look_encl(*p, t, k as int) {
                assert(t < k);
            }
        }
    }
    found
}

/// Whether every `(*ACCEPT)` of `p` is a `spec_napl::acc_n_at` one
/// (`spec_napl::acc_n`): what `vm::bt::bt_scan` and
/// `btvalidate::layout_base` ask of a program with a non-atomic
/// lookaround and an `(*ACCEPT)`, under their bound of 0x1000
/// instructions.
pub(crate) fn acc_n_x<U>(p: &Program<U>) -> (r: bool)
    ensures
        r == acc_n(*p),
{
    let n = p.insts.len();
    let mut k = 0;
    while k < n
        invariant
            n == p.insts@.len(),
            k <= n,
            forall|i: int| 0 <= i < k && #[trigger] crate::vm::spec::accept_at(*p, i) ==> acc_n_at(*p, i),
        decreases n - k,
    {
        if super::btenc::accept_x(p, k) && !acc_n_at_x(p, k) {
            return false;
        }
        k += 1;
    }
    true
}

// ---- The run ----

/// What a frame's site says against the scan's bound [`acc_t`]: a frame
/// below it is one `spec::top_mark` passes over (with the flag, below
/// the closed site, so no closed frame and no mark); one at or above the
/// lookarounds' first site is a lookaround's mark, of the instruction
/// the site names.
pub(crate) proof fn lemma_site_a(fr: Seq<int>, b: int, p: Program<u8>, l: BtLay, ch: ChoiceC)
    requires
        frame_enc(fr, b, p, l, ch),
        marks_ok(p, l),
        !l.scs,
        l.napl ==> csite_ok(p, l),
        forall|s: int| 0 <= s < nsites(l) ==> 0 <= #[trigger] l.sitek[s] < p.insts@.len(),
    ensures
        fr[b] < acc_t(l) ==> passed(ch, true),
        fr[b] >= l.l0 ==> (ch matches ChoiceC::Mark(y, k) && k is Look && y.pc == l.sitek[fr[b]]),
{
    if l.napl {
        super::btnapl::lemma_site_n(fr, b, p, l, ch);
        // The closed site is below the marks': its instruction is a
        // `LookEnd`.
        let c = csite(l);
        assert(p.insts@[l.sitek[c]] is LookEnd);
        assert(c < l.m0);
        assert(!super::btscs::rs_fr(l, ch));
    } else {
        super::btgroup::lemma_site_mark(fr, b, p, l, ch);
    }
}

/// `(*ACCEPT)` ends a positive lookaround at its mark `st[j]` that is no
/// assertion condition's, a group lookaround or (VS-napl-acc) a
/// `look_n_at` one (`spec::accept_look`, `spec_napl::accept_n`): on past
/// its `LookEnd` at the mark's position with its match start, the stack
/// cut below the mark.
pub(crate) proof fn lemma_acc_look_pos(p: Program<u8>, c: Config, st: Seq<ChoiceC>, j: int, m: Config)
    requires
        0 <= j < st.len(),
        st[j] == ChoiceC::Mark(m, MarkKind::Look),
        !crate::vm::spec::look_c_at(p, m.pc),
        look_gc_at(p, m.pc) || look_n_at(p, m.pc),
        !(p.insts@[m.pc] matches Inst::LookStart { look, cond_no, .. } && look.negated && cond_no is None),
    ensures
        p.insts@[m.pc] matches Inst::LookStart { look, .. } && !look.negated,
        accept_look(p, c, st, j) == GroupNext::Go(
            Config { pc: p.insts@[m.pc]->end as int + 1, pos: m.pos, start: m.start, ..c },
            st.subrange(0, j),
        ),
{
    if look_n_at(p, m.pc) {
        crate::vm::spec_napl::lemma_look_n_apart(p, m.pc);
    }
}

} // verus!
