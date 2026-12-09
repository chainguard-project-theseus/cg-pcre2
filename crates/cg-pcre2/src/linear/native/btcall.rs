//! The backtracking JIT's native search as the VM sees it (BT1c, BT-F,
//! docs/jit.md sections 3.1, 3.2 and 3.9;
//! verus/theorems/JIT1.md statements 14 and 16): the block a search's code
//! starts with ([`bt_block0`]), what a returned status and block answer
//! ([`bt_searched`]: the leftmost start whose attempt, the state model's
//! run `vm_run_c`, matches, each attempt within the fuel the block's
//! credit word gives), and the proof that connects them.
//!
//! [`lemma_bt_native`] is JS3' for the call, from BT1b-ii's
//! `btnative::lemma_bt_native`: code [`check_bt_program`] accepted
//! (`bt_program_code`), run by the hardware as S-jit-2's model runs it
//! ([`bt_ran`]: `btsim::exec_b` from the ABI's entry) from a block
//! [`bt_block0`] describes, that returns status 0 or 1 answers as
//! `vm_run_c` does at each start it tried, each attempt in at most as many
//! of its steps as the credit word holds. The only trusted link left is the C API's call,
//! `exec::pages_call_bt` (S-jit-3), which ensures [`bt_ran`];
//! `exec::BtMap::run` calls the lemma once on every native answer, and the
//! VM's side (`vm::bt`) is proved from what it ensures.
//!
//! [`BtPlan`] is a program's code as the VM keeps it: the layout and the
//! shape `btemit::emit` made the words with, which the block is filled
//! from.

// Block indexes are below 4096 words.
#![allow(clippy::cast_possible_truncation)]

use vstd::prelude::*;

use super::btcheck::Shape;
#[cfg(verus_keep_ghost)]
use super::btcheck::{BtEnv, Facts, cert_bt, entry_bt};
#[cfg(verus_keep_ghost)]
pub(crate) use super::btcut::cut_fits;
#[cfg(verus_keep_ghost)]
use super::btenc::Ctx;
use super::btenc::{B_AT, B_END, BtCode, V0};
#[cfg(verus_keep_ghost)]
use super::btenc::{
    B_CALLS, B_ENDANCHORED, B_FLOOR, B_HI, B_NOTBOL, B_NOTEMPTY, B_NOTEMPTY_ATSTART, B_NOTEOL,
    B_OFFSET, B_UNSET, B_ZERO,
};
#[cfg(verus_keep_ghost)]
use super::btlowered::words_lowered;
#[cfg(verus_keep_ghost)]
use super::btnative::{
    bt_entry, bt_fuel, dec_slot, ends_within, fails_within, fin, finds_within, found_of, led_b,
    searched, vans, vanswer,
};
#[cfg(verus_keep_ghost)]
use super::btrun::{call_words, data_in, enc_slot, sized_b, vars_enc};
#[cfg(verus_keep_ghost)]
use super::btsim::{BMem, Bm, bt_code, exec_b, inst_ok, nl_unit, nonutf, reads_nl};
#[cfg(verus_keep_ghost)]
pub(crate) use super::btsim::{BtLay, blast, d0, nv, vmark, vstart};
// BT-mark part 3: `B_LAST`'s word decoded, for `vm::bt`'s mark route.
#[cfg(verus_keep_ghost)]
pub(crate) use super::btnative::dec_mark;
#[cfg(verus_keep_ghost)]
use super::btskip::{lemma_led_rejects, lemma_led_rejects_cv};
#[cfg(verus_keep_ghost)]
use super::btutf::{
    anchors_ok, anchors_okc, anchors_okl, ascii_from, cv_okl, lemma_cv_okl_nonutf,
    lemma_cv_okl_norec, lemma_run_ascii, lemma_run_view, lemma_run_view_cv, reads_ascii,
};
#[cfg(verus_keep_ghost)]
use super::btutf_rec::{cv_okr, lemma_cvr_nonutf, lemma_cvr_okl, lemma_run_view_cvr};
use super::btvalidate::{BtLayout, check_bt_program};
#[cfg(verus_keep_ghost)]
use super::btvalidate::{
    bt_program_code, bt_program_insns, lemma_bt_program_code, lemma_bt_program_code_insns,
    lemma_bt_program_insns,
};
#[cfg(verus_keep_ghost)]
use super::check::{Insn, enc, le_words, m64, wf_bt};
#[cfg(verus_keep_ghost)]
use super::op::x64::xbtn::x64_bt_program_code;
#[cfg(verus_keep_ghost)]
use crate::vm::CodeUnit;
use crate::vm::exec::Outcome;
#[cfg(verus_keep_ghost)]
use crate::vm::exec::start_config;
#[cfg(verus_keep_ghost)]
use crate::vm::prog::Inst;
use crate::vm::prog::Program;
#[cfg(verus_keep_ghost)]
use crate::vm::spec::{
    AttemptView, ChoiceC, Ended, Found, cut_view, lemma_run_cs_c, lemma_run_cs_start, no_verb,
    plain, vm_run_c, vm_run_cs, vm_run_cv,
};

verus! {

broadcast use super::btsim::lemma_bchk_len, super::btsim::lemma_bk, super::btsim::lemma_vs_len;

/// A block's words as integers.
pub open spec fn u64s(s: Seq<u64>) -> Seq<int> {
    s.map_values(|w: u64| w as int)
}

/// The word of an unset capture slot (`PCRE2_UNSET`).
pub open spec fn unset_word() -> int {
    0xFFFF_FFFF_FFFF_FFFF
}

/// `blk` is the block a search from `at` starts with, for the layout `l`:
/// its words (to the data's end), each a 64-bit value; without a next
/// start's skip, the capture slots unset, the registers zero and the match
/// start `at` (`start_config`: with one, the entry's stub enters the skip,
/// and the set-up after it writes them before the first attempt);
/// the start `at` in `B_AT`, the last start in `B_HI` at least `at`, and
/// the words the next start resets the variables from (BT-F); and the
/// program's data words. The call's words (the credit, the heap room, the
/// start offset and the flags) are the caller's, each flag 0 or 1.
pub closed spec fn bt_block0(l: BtLayout, blk: Seq<int>, at: int) -> bool {
    let ll = l.lay();
    &&& blk.len() == d0(ll) + ll.data.len()
    &&& forall|i: int| 0 <= i < blk.len() ==> 0 <= #[trigger] blk[i] < 0x1_0000_0000_0000_0000
    &&& ll.skip.len() == 0 ==> vars0(ll, blk, at)
    &&& blk.subrange(d0(ll), d0(ll) + ll.data.len()) == ll.data
    &&& blk[B_NOTEMPTY as int] <= 1
    &&& blk[B_NOTEMPTY_ATSTART as int] <= 1
    &&& blk[B_ENDANCHORED as int] <= 1
    &&& blk[B_AT as int] == at
    &&& at <= blk[B_HI as int]
    &&& blk[B_UNSET as int] == unset_word()
    &&& blk[B_ZERO as int] == 0
    &&& blk[B_NOTBOL as int] <= 1
    &&& blk[B_NOTEOL as int] <= 1
    // BT-mark part 3: `B_LAST` holds a mark's encoding (`enc_mark`), the
    // call's last mark or none.
    &&& ll.mark ==> (blk[blast(ll)] == unset_word() || blk[blast(ll)] < 0x7FFF_FFFF_FFFF_FFFF)
}

/// The variables of a search from `at`: the capture slots unset, the
/// registers zero, the match start `at` and, in a program that sets a
/// mark, the mark unset.
pub(crate) open spec fn vars0(ll: BtLay, blk: Seq<int>, at: int) -> bool {
    &&& blk.subrange(V0 as int, V0 + ll.nslots) == Seq::new(ll.nslots as nat, |_j: int| unset_word())
    &&& blk.subrange(V0 + ll.nslots, vstart(ll)) == Seq::new(ll.nregs as nat, |_j: int| 0int)
    &&& blk[vstart(ll)] == at
    &&& ll.mark ==> blk[vmark(ll)] == unset_word()
}

/// [`bt_block0`] from its parts, word by word.
pub(crate) proof fn lemma_block0_intro(l: BtLayout, blk: Seq<int>, at: int)
    requires
        blk.len() == d0(l.lay()) + l.lay().data.len(),
        forall|i: int| 0 <= i < blk.len() ==> 0 <= #[trigger] blk[i] < 0x1_0000_0000_0000_0000,
        l.lay().skip.len() == 0 ==> forall|q: int| 0 <= q < l.lay().nslots ==> #[trigger] blk[V0 + q] == unset_word(),
        l.lay().skip.len() == 0 ==> forall|q: int| 0 <= q < l.lay().nregs ==> #[trigger] blk[V0 + l.lay().nslots + q] == 0,
        l.lay().skip.len() == 0 ==> blk[vstart(l.lay())] == at,
        blk[B_NOTEMPTY as int] <= 1,
        blk[B_NOTEMPTY_ATSTART as int] <= 1,
        blk[B_ENDANCHORED as int] <= 1,
        blk[B_AT as int] == at,
        at <= blk[B_HI as int],
        blk[B_UNSET as int] == unset_word(),
        blk[B_ZERO as int] == 0,
        blk[B_NOTBOL as int] <= 1,
        blk[B_NOTEOL as int] <= 1,
        forall|q: int| 0 <= q < l.lay().data.len() ==> #[trigger] blk[d0(l.lay()) + q] == l.lay().data[q],
        vstart(l.lay()) == V0 + l.lay().nslots + l.lay().nregs,
        0 <= l.lay().nslots,
        0 <= l.lay().nregs,
        l.lay().mark && l.lay().skip.len() == 0 ==> blk[vmark(l.lay())] == unset_word(),
        l.lay().mark ==> (blk[blast(l.lay())] == unset_word() || blk[blast(l.lay())] < 0x7FFF_FFFF_FFFF_FFFF),
    ensures
        bt_block0(l, blk, at),
{
    let ll = l.lay();
    if ll.skip.len() == 0 {
        assert(blk.subrange(V0 as int, V0 + ll.nslots) =~= Seq::new(ll.nslots as nat, |_j: int| unset_word())) by {
            assert forall|q: int| 0 <= q < ll.nslots implies #[trigger] blk.subrange(V0 as int, V0 + ll.nslots)[q]
                == unset_word() by {
                assert(blk[V0 + q] == unset_word());
            }
        }
        assert(blk.subrange(V0 + ll.nslots, vstart(ll)) =~= Seq::new(ll.nregs as nat, |_j: int| 0int)) by {
            assert forall|q: int| 0 <= q < ll.nregs implies #[trigger] blk.subrange(V0 + ll.nslots, vstart(ll))[q]
                == 0int by {
                assert(blk[V0 + ll.nslots + q] == 0);
            }
        }
    }
    assert(blk.subrange(d0(ll), d0(ll) + ll.data.len()) =~= ll.data) by {
        assert forall|q: int| 0 <= q < ll.data.len() implies #[trigger] blk.subrange(d0(ll), d0(ll) + ll.data.len())[q]
            == ll.data[q] by {
            assert(blk[d0(ll) + q] == ll.data[q]);
        }
    }
}

/// [`bt_block0`] across a write of `B_LAST` ([`blast`], BT-mark part 3)
/// with a mark's encoding: the word is past the variables and before the
/// data, apart from every other word it states.
pub(crate) proof fn lemma_block0_last(l: BtLayout, blk: Seq<int>, at: int, w: int)
    requires
        bt_block0(l, blk, at),
        l.lay().mark,
        w == unset_word() || 0 <= w < 0x7FFF_FFFF_FFFF_FFFF,
    ensures
        bt_block0(l, blk.update(blast(l.lay()), w), at),
{
    let ll = l.lay();
    let b2 = blk.update(blast(ll), w);
    assert(b2.subrange(d0(ll), d0(ll) + ll.data.len()) =~= blk.subrange(d0(ll), d0(ll) + ll.data.len()));
    if ll.skip.len() == 0 {
        assert(b2.subrange(V0 as int, V0 + ll.nslots) =~= blk.subrange(V0 as int, V0 + ll.nslots));
        assert(b2.subrange(V0 + ll.nslots, vstart(ll)) =~= blk.subrange(V0 + ll.nslots, vstart(ll)));
    }
}

/// The block's credit word covers more calls than the program has
/// instructions (`l.heads`, one each), so the skip from the call's start
/// steps only over starts whose attempt would have failed within it (the
/// writes before the first unit test, and that test), and is a 32-bit
/// count.
pub open spec fn calls_ok(l: BtLayout, blk: Seq<int>) -> bool {
    l.heads@.len() < blk[B_CALLS as int] < 0x1_0000_0000
}

/// The view `v` is one the block `blk` describes over the window `w`: the
/// window, which is the whole subject (a backreference reads the group's
/// text from it), no match start in the view (each step reads it from its
/// configuration), the caller's start offset, the three flags a match's
/// test reads, `NOTBOL` and `NOTEOL` (the anchors'), the floor (`\b`'s)
/// and the true end, the window's. Nothing else of the view is read by a
/// program layer 1 encodes (no lookaround).
pub(crate) open spec fn view_fits<U>(v: AttemptView<U>, w: Seq<U>, blk: Seq<int>) -> bool {
    &&& v.s == w
    &&& v.whole == w
    &&& v.start == 0
    &&& v.start_offset == blk[B_OFFSET as int]
    &&& v.notempty == (blk[B_NOTEMPTY as int] != 0)
    &&& v.notempty_atstart == (blk[B_NOTEMPTY_ATSTART as int] != 0)
    &&& v.endanchored == (blk[B_ENDANCHORED as int] != 0)
    &&& v.notbol == (blk[B_NOTBOL as int] != 0)
    &&& v.noteol == (blk[B_NOTEOL as int] != 0)
    &&& v.floor == blk[B_FLOOR as int]
    &&& v.true_end == w.len()
}

/// The 64 bytes past the class map the code reads (the vector skip's
/// constants, `btsim::vk_of`): the layout's range's first unit 16 times,
/// then its span 16 times, then the second range's.
pub closed spec fn bt_vk(l: BtLayout) -> Seq<u8> {
    super::btsim::vk_of(l.lay())
}

/// The byte of [`bt_vk`] at `q` for the ranges `vlo`, `vspan`, `vlo2` and
/// `vspan2`.
spec fn vk_at(q: int, vlo: u8, vspan: u8, vlo2: u8, vspan2: u8) -> u8 {
    if q < 16 {
        vlo
    } else if q < 32 {
        vspan
    } else if q < 48 {
        vlo2
    } else {
        vspan2
    }
}

/// [`bt_vk`] of a layout whose ranges are `vlo`, `vspan`, `vlo2` and
/// `vspan2`.
fn vk_from(vlo: u8, vspan: u8, vlo2: u8, vspan2: u8, Ghost(l): Ghost<BtLayout>) -> (r: Vec<u8>)
    requires
        vlo == l.vlo && vspan == l.vspan && vlo2 == l.vlo2 && vspan2 == l.vspan2,
    ensures
        r@ == bt_vk(l),
        r@.len() == 64,
{
    let mut r: Vec<u8> = Vec::with_capacity(64);
    let mut j = 0;
    while j < 64
        invariant
            j <= 64,
            r@.len() == j,
            forall|q: int| 0 <= q < j ==> #[trigger] r@[q] == vk_at(q, vlo, vspan, vlo2, vspan2),
        decreases 64 - j,
    {
        r.push(
            if j < 16 {
                vlo
            } else if j < 32 {
                vspan
            } else if j < 48 {
                vlo2
            } else {
                vspan2
            },
        );
        j += 1;
    }
    assert(r@ =~= super::btsim::vk_of(l.lay()));
    r
}

/// [`bt_vk`] of the layout `l`.
pub fn bt_vk_bytes(l: &BtLayout) -> (r: Vec<u8>)
    ensures
        r@ == bt_vk(*l),
        r@.len() == 64,
{
    vk_from(l.vlo, l.vspan, l.vlo2, l.vspan2, Ghost(*l))
}

/// A capture slot's word as the state model holds it.
pub(crate) open spec fn word_slot(w: int) -> Option<int> {
    if w == unset_word() {
        None
    } else {
        Some(w)
    }
}

/// What a block a match returned reports: the match start, the end and
/// the capture slots.
pub(crate) open spec fn bt_found(l: BtLay, blk: Seq<int>) -> Found {
    (blk[vstart(l)], blk[B_END as int], Seq::new(l.nslots as nat, |j: int| word_slot(blk[V0 + j])))
}

/// What a block of a program that sets a mark reports of the marks
/// (BT-mark part 3): the mark variable's ([`vmark`], the match path's
/// mark) and `B_LAST`'s ([`blast`], the call's last mark), each decoded
/// (`btnative::dec_mark`: 0 for none).
pub(crate) open spec fn bt_marks(l: BtLay, blk: Seq<int>) -> crate::vm::spec::MarkPair {
    crate::vm::spec::MarkPair {
        mark: super::btnative::dec_mark(blk[vmark(l)]),
        last: super::btnative::dec_mark(blk[blast(l)]),
    }
}

/// The state model's attempt of `p` at `r` over `v` (`vm_run_c` from
/// `start_config`) ends with no match within `n0` steps.
pub(crate) open spec fn fails_c<U: CodeUnit>(p: Program<U>, v: AttemptView<U>, r: int, n0: int) -> bool {
    exists|n: nat| n <= n0 && #[trigger] vm_run_c(p, v, start_config(p, r), Seq::<ChoiceC>::empty(), n) == Some(None::<Found>)
}

/// The state model's attempt of `p` at `r` over `v` ends with the match
/// `fd` within `n0` steps.
pub(crate) open spec fn finds_c<U: CodeUnit>(p: Program<U>, v: AttemptView<U>, r: int, n0: int, fd: Found) -> bool {
    exists|n: nat| n <= n0 && #[trigger] vm_run_c(p, v, start_config(p, r), Seq::<ChoiceC>::empty(), n) == Some(Some(fd))
}

/// What a native search of `p` over the window `w` from `at` answers when
/// it returns status `s` and the block `blk`, having started with `blk0`
/// (JS3', docs/jit.md section 3.9; BT-F): for every view the block
/// describes, status 1 is the leftmost start `q` from `at` to `B_HI`
/// whose attempt (the state model's run from `start_config`) ends with
/// the match the block reports, every attempt before it ending with no
/// match; `q` is the block's `B_AT`. Status 0 is every attempt from `at`
/// to `B_HI` ending with no match. Each attempt ends within as many steps
/// as the credit word (`B_CALLS`) held. Status 3 (the bail class's) is
/// every attempt from `at` to the block's `B_AT` (exclusive, at most
/// `B_HI`) ending with no match, that one not decided. Status 2 (a bail)
/// answers nothing.
/// For a UTF program it answers for the views [`utf_view`] admits.
/// In UTF mode under `PCRE2_MATCH_INVALID_UTF` (`btutf::lazy_cut`) the same
/// holds over the view cut at any first fragment's
/// end at or past `at` ([`cut_searched`], `btcut::lemma_run_cut`, #835).
/// The answers above are of a program with no mark-setting verb; one with
/// such a verb answers over the run with marks ([`mark_searched`], BT-mark
/// part 3).
pub closed spec fn bt_searched<U: CodeUnit>(
    p: Program<U>,
    w: Seq<U>,
    at: int,
    blk0: Seq<int>,
    s: int,
    blk: Seq<int>,
    l: BtLayout,
) -> bool {
    &&& forall|v: AttemptView<U>|
        #![trigger view_fits(v, w, blk0)]
        view_fits(v, w, blk0) && utf_view(p, v, at, l.lay().bail) && !super::btskipn::mk(p) ==> {
            let k = blk0[B_CALLS as int];
            let hi = blk0[B_HI as int];
            let q = blk[B_AT as int];
            &&& crate::vm::spec_nl::plain_nl(p) ==> s == 1 ==> at <= q <= hi && (forall|r: int| at <= r < q ==> #[trigger] fails_c(p, v, r, k))
                && finds_c(p, v, q, k, bt_found(l.lay(), blk))
            &&& crate::vm::spec_nl::plain_nl(p) ==> s == 3 ==> at <= q <= hi && forall|r: int| at <= r < q ==> #[trigger] fails_c(p, v, r, k)
            &&& crate::vm::spec_nl::plain_nl(p) ==> s == 0 ==> forall|r: int| at <= r <= hi ==> #[trigger] fails_c(p, v, r, k)
            &&& !crate::vm::spec_nl::plain_nl(p) && scs_call(l, blk0, v) ==> verb_searched(p, v, at, hi, k, s, q, bt_found(l.lay(), blk), vanswer(blk))
            &&& p.utf && crate::vm::spec_nl::plain_nl(p) && super::btutf::lazy_cut(p) ==> cut_searched(p, v, at, blk0, s, blk, l)
        }
    // BT-mark part 3: a program with a mark-setting verb.
    &&& mark_searched(p, w, at, blk0, s, blk, l)
}

/// The state model's attempt of a program with a mark-setting verb at
/// `r` over `v`, from the last mark `l0` (`vm_run_cm` from
/// `start_config`, VS-mark), ends with `o` (its end and marks) within
/// `n0` steps.
pub(crate) open spec fn ends_cm<U: CodeUnit>(
    p: Program<U>,
    v: AttemptView<U>,
    r: int,
    n0: int,
    l0: int,
    o: (Ended, crate::vm::spec::MarkPair),
) -> bool {
    exists|n: nat|
        n <= n0 && #[trigger] crate::vm::spec::vm_run_cm(p, v, l0, start_config(p, r), Seq::<ChoiceC>::empty(), n) == Some(o)
}

/// [`bt_searched`] of a program with a mark-setting verb (BT-mark part
/// 3), outside UTF mode or, with the bail class, in it (BT-verbs-mu),
/// for a search of one start (`B_HI` is `at`), over
/// the run with marks from the call's last mark (`B_LAST`'s,
/// `btnative::dec_mark`): status 1 the attempt's match with the block's
/// marks ([`bt_marks`]); status 0 the verb's outcome or no match
/// ([`verb_ended`]), with no mark and the block's last mark. It holds for
/// a context map that gives the mark-setting verbs' moves
/// (`spec_csm::ctx_marks`) of a program with no `(*SKIP:NAME)`, or with
/// no lookaround or recursion and a map that gives their moves
/// (`spec_csm::sk_csm`, BT-skipname), which is
/// what the run with static boundaries and marks the code takes
/// (`btnative::searched_m`) needs to be the run with marks
/// (`spec_csm::lemma_run_csm_start`); the caller's route has both.
/// Opaque, so that a theorem of a program with no such verb carries none
/// of it.
#[verifier::opaque]
pub(crate) open spec fn mark_searched<U: CodeUnit>(
    p: Program<U>,
    w: Seq<U>,
    at: int,
    blk0: Seq<int>,
    s: int,
    blk: Seq<int>,
    l: BtLayout,
) -> bool {
    forall|v: AttemptView<U>|
        #![trigger view_fits(v, w, blk0)]
        view_fits(v, w, blk0) && utf_view(p, v, at, l.lay().bail) && super::btskipn::mk(p) && blk0[B_HI as int]
            == at && crate::vm::spec_csm::ctx_marks(p, l.lay().ctx) && crate::vm::spec_csm::sk_csm(p, l.lay().ctx) ==> {
            let k = blk0[B_CALLS as int];
            let l0 = super::btnative::dec_mark(blk0[blast(l.lay())]);
            let mp = bt_marks(l.lay(), blk);
            &&& s == 1 ==> ends_cm(p, v, at, k, l0, (Ended::Match(bt_found(l.lay(), blk)), mp))
            &&& s == 0 ==> ends_cm(p, v, at, k, l0, (verb_ended(blk), crate::vm::spec::MarkPair { mark: 0, last: mp.last }))
        }
}

/// [`bt_searched`] at one view, of a program with a mark-setting verb
/// (BT-mark part 3, [`mark_searched`]).
pub(crate) proof fn lemma_mark_searched_at<U: CodeUnit>(
    p: Program<U>,
    w: Seq<U>,
    at: int,
    blk0: Seq<int>,
    s: int,
    blk: Seq<int>,
    l: BtLayout,
    v: AttemptView<U>,
)
    requires
        bt_searched(p, w, at, blk0, s, blk, l),
        view_fits(v, w, blk0),
        utf_view(p, v, at, l.lay().bail),
        super::btskipn::mk(p),
        blk0[B_HI as int] == at,
        crate::vm::spec_csm::ctx_marks(p, l.lay().ctx),
        crate::vm::spec_csm::sk_csm(p, l.lay().ctx),
    ensures
        s == 1 ==> ends_cm(
            p,
            v,
            at,
            blk0[B_CALLS as int],
            super::btnative::dec_mark(blk0[blast(l.lay())]),
            (Ended::Match(bt_found(l.lay(), blk)), bt_marks(l.lay(), blk)),
        ),
        s == 0 ==> ends_cm(
            p,
            v,
            at,
            blk0[B_CALLS as int],
            super::btnative::dec_mark(blk0[blast(l.lay())]),
            (verb_ended(blk), crate::vm::spec::MarkPair { mark: 0, last: bt_marks(l.lay(), blk).last }),
        ),
{
    reveal(mark_searched);
}

/// The C side's premise for code that narrows the view (BT-scs,
/// `btscs`): a call with `NOTEOL` off (the C API runs the VM for the
/// rest, JS8) over a view whose end is the whole subject's.
pub(crate) open spec fn scs_call<U>(l: BtLayout, blk0: Seq<int>, v: AttemptView<U>) -> bool {
    l.lay().scs ==> blk0[B_NOTEOL as int] == 0 && v.whole.len() <= v.end
}

/// The state model's attempt of a program with verbs at `r` over `v`
/// (`vm_run_cv` from `start_config`, VS-verbs) ends with `o` within `n0`
/// steps.
pub(crate) open spec fn ends_cv<U: CodeUnit>(p: Program<U>, v: AttemptView<U>, r: int, n0: int, o: Ended) -> bool {
    exists|n: nat| n <= n0 && #[trigger] vm_run_cv(p, v, start_config(p, r), Seq::<ChoiceC>::empty(), n) == Some(o)
}

/// [`bt_searched`] of a program with verbs (BT-verbs), over `vm_run_cv`:
/// status 1 the leftmost start `q` whose attempt matches; status 0 with
/// no verb's outcome `vo` (`btnative::vanswer`) every attempt failing,
/// and with one a start whose attempt ended with it, every attempt before
/// it failing; status 3 every attempt before `q` failing.
pub(crate) open spec fn verb_searched<U: CodeUnit>(
    p: Program<U>,
    v: AttemptView<U>,
    at: int,
    hi: int,
    k: int,
    s: int,
    q: int,
    fd: Found,
    vo: Option<Ended>,
) -> bool {
    &&& s == 1 ==> at <= q <= hi && (forall|r: int| at <= r < q ==> #[trigger] ends_cv(p, v, r, k, Ended::NoMatch)) && ends_cv(
        p,
        v,
        q,
        k,
        Ended::Match(fd),
    )
    &&& s == 3 ==> at <= q <= hi && forall|r: int| at <= r < q ==> #[trigger] ends_cv(p, v, r, k, Ended::NoMatch)
    &&& s == 0 && vo is None ==> forall|r: int| at <= r <= hi ==> #[trigger] ends_cv(p, v, r, k, Ended::NoMatch)
    &&& s == 0 && vo is Some ==> exists|x: int|
        at <= x <= hi && (forall|r: int| at <= r < x ==> #[trigger] ends_cv(p, v, r, k, Ended::NoMatch)) && #[trigger] ends_cv(
            p,
            v,
            x,
            k,
            vo->0,
        )
}

/// The views of a UTF program `p` the code's answers hold over, for a
/// search from `at`. Without the bail class, those whose every unit from
/// the one before `at` on is below 0x80 (BT-U, `btutf::lemma_run_ascii`):
/// the code reads no unit before an attempt's start but `\b`'s one. With
/// it, every view whose floor is at most `at`, any subject: the code bails
/// at the first unit at or above 0x80 it reads, `.` reading the unit after
/// its own too and a lookbehind the unit before its place, and reads none
/// below the floor, so each attempt it decides read below 0x80 from the
/// floor on (`btutf::lemma_run_view`), but for a caseless backreference's
/// mismatch against such a unit (`btutf::refi_rd`, #1440).
pub(crate) open spec fn utf_view<U: CodeUnit>(p: Program<U>, v: AttemptView<U>, at: int, bail: bool) -> bool {
    p.utf ==> (ascii_from(v.s, at - 1) && !bail) || (bail && v.floor <= at)
}

/// [`bt_searched`] over the view `v` cut at each first fragment's end `f`
/// at or past `at` (`btcut::cut_fits`, #835): the starts the search decided
/// up to `f` answer the same there, and a match from a start by `f` is
/// the cut view's.
pub(crate) open spec fn cut_searched<U: CodeUnit>(
    p: Program<U>,
    v: AttemptView<U>,
    at: int,
    blk0: Seq<int>,
    s: int,
    blk: Seq<int>,
    l: BtLayout,
) -> bool {
    forall|f: int|
        #![trigger cut_fits(v, f)]
        cut_fits(v, f) && at <= f ==> {
            let cv = cut_view(v, f);
            let k = blk0[B_CALLS as int];
            let hi = blk0[B_HI as int];
            let q = blk[B_AT as int];
            &&& s == 1 && q <= f ==> (forall|r: int| at <= r < q ==> #[trigger] fails_c(p, cv, r, k)) && finds_c(
                p,
                cv,
                q,
                k,
                bt_found(l.lay(), blk),
            )
            &&& s == 3 ==> forall|r: int| at <= r < q && r <= f ==> #[trigger] fails_c(p, cv, r, k)
            &&& s == 0 ==> forall|r: int| at <= r <= hi && r <= f ==> #[trigger] fails_c(p, cv, r, k)
        }
}

/// A wide view's copy has its program's verbs (BT-verbs-mu): the view
/// changes no verb's instruction and makes none (`spec_wview::wview_inst`),
/// so it sets a mark or has a `(*SKIP:NAME)` as its program does.
proof fn lemma_wcopy_mk(p: Program<u8>, w: Program<u8>)
    requires
        crate::vm::spec_wview::wcopy(p, w),
    ensures
        super::btskipn::mk(w) == super::btskipn::mk(p),
{
    assert forall|k: int| 0 <= k < p.insts@.len() implies (p.insts@[k] is Verb || w.insts@[k] is Verb) ==> #[trigger] w.insts@[k]
        == p.insts@[k] by {
        assert(w.insts@[k] == crate::vm::spec_wview::wview_inst(p, k, w.literals@.len() - crate::vm::spec_wview::wtab(p)));
    }
    assert forall|k: int| 0 <= k < p.insts@.len() implies #[trigger] crate::vm::spec::mark_name(w, k) == crate::vm::spec::mark_name(
        p,
        k,
    ) && crate::vm::spec::skip_named(w, k) == crate::vm::spec::skip_named(p, k) by {
        assert(w.insts@[k] == p.insts@[k] || !(p.insts@[k] is Verb || w.insts@[k] is Verb));
    }
    if crate::vm::spec::no_mark(p) {
        assert forall|k: int| 0 <= k < w.insts@.len() implies #[trigger] crate::vm::spec::mark_name(w, k) is None by {
            assert(crate::vm::spec::mark_name(p, k) is None);
        }
    }
    if crate::vm::spec::no_mark(w) {
        assert forall|k: int| 0 <= k < p.insts@.len() implies #[trigger] crate::vm::spec::mark_name(p, k) is None by {
            assert(crate::vm::spec::mark_name(w, k) is None);
        }
    }
    if crate::vm::spec::no_skip_name(p) {
        assert forall|k: int| 0 <= k < w.insts@.len() implies #[trigger] crate::vm::spec::skip_named(w, k) is None by {
            assert(crate::vm::spec::skip_named(p, k) is None);
        }
    }
    if crate::vm::spec::no_skip_name(w) {
        assert forall|k: int| 0 <= k < p.insts@.len() implies #[trigger] crate::vm::spec::skip_named(p, k) is None by {
            assert(crate::vm::spec::skip_named(w, k) is None);
        }
    }
}

/// The plan's program `w` is the copy of `p`'s wide view and answers for
/// it (BT-wide option b, #1825; `btwide::wview_route`): `p` holds the
/// run lemma's premises (`spec_wview::wview_premises`), is plain but for
/// conditions on the capture state and counted groups (`spec_wview::wcv`,
/// BT-refu-wide-cv, #1924) and has no lazy search (`btutf::lazy_cut`), so
/// no cut is asked of its code. Every `\R` of `p` is lone in UTF mode
/// (`spec_wview::wcv`'s `nl_lone`), which the view gives as `NlWide`
/// (BT-R-utf, #1784): its answers are [`lemma_plan_searched`]'s.
pub(crate) open spec fn plan_view(p: Program<u8>, w: Program<u8>) -> bool {
    &&& crate::vm::spec_wview::wcopy(p, w)
    &&& crate::vm::spec_wview::wview_premises(p)
    &&& crate::vm::spec_wview::wcv(p)
    &&& !super::btutf::lazy_cut(p)
}

/// [`lemma_wcopy_attempts`] over `vm_run_cv` (BT-refu-wide-cv, #1924):
/// the copy's attempts end alike with verbs' outcomes too
/// (`spec_wview::lemma_wcopy_run_cv`). It asks no `nl_free`: a `\R` of
/// `p` steps as the view's `NlWide` (BT-R-utf, #1784).
proof fn lemma_wcopy_attempts_cv(p: Program<u8>, w: Program<u8>)
    requires
        plan_view(p, w),
    ensures
        forall|v: AttemptView<u8>, r: int, k: int, o: Ended| ends_cv(w, v, r, k, o) ==> #[trigger] ends_cv(p, v, r, k, o),
{
    assert forall|v: AttemptView<u8>, r: int, k: int, o: Ended| ends_cv(w, v, r, k, o) implies #[trigger] ends_cv(
        p,
        v,
        r,
        k,
        o,
    ) by {
        let n = choose|n: nat| n <= k && #[trigger] vm_run_cv(w, v, start_config(w, r), Seq::<ChoiceC>::empty(), n) == Some(o);
        assert(start_config(w, r) == start_config(p, r));
        crate::vm::spec_wview::lemma_wcopy_run_cv(p, w, v, start_config(p, r), Seq::<ChoiceC>::empty(), n);
    }
}

/// The attempts of a wide view's copy are its program's: from the same
/// start, within the same steps, they end alike (`spec_wview::lemma_wcopy_run`;
/// the start's registers and slots are sized by `p`'s, which `w` shares).
/// Without a `\R` (BT-R-utf, #1784: one steps as the view's `NlWide`
/// over `vm_run_cv` only, [`lemma_wcopy_attempts_c_cv`]).
proof fn lemma_wcopy_attempts(p: Program<u8>, w: Program<u8>)
    requires
        plan_view(p, w),
        crate::vm::spec_nl::nl_free(p),
    ensures
        forall|v: AttemptView<u8>, r: int, k: int| fails_c(w, v, r, k) ==> #[trigger] fails_c(p, v, r, k),
        forall|v: AttemptView<u8>, r: int, k: int, fd: Found| finds_c(w, v, r, k, fd) ==> #[trigger] finds_c(p, v, r, k, fd),
{
    assert forall|v: AttemptView<u8>, r: int, k: int| fails_c(w, v, r, k) implies #[trigger] fails_c(p, v, r, k) by {
        let n = choose|n: nat| n <= k && #[trigger] vm_run_c(w, v, start_config(w, r), Seq::<ChoiceC>::empty(), n) == Some(
            None::<Found>,
        );
        assert(start_config(w, r) == start_config(p, r));
        crate::vm::spec_wview::lemma_wcopy_run(p, w, v, start_config(p, r), Seq::<ChoiceC>::empty(), n);
    }
    assert forall|v: AttemptView<u8>, r: int, k: int, fd: Found| finds_c(w, v, r, k, fd) implies #[trigger] finds_c(
        p,
        v,
        r,
        k,
        fd,
    ) by {
        let n = choose|n: nat| n <= k && #[trigger] vm_run_c(w, v, start_config(w, r), Seq::<ChoiceC>::empty(), n) == Some(
            Some(fd),
        );
        assert(start_config(w, r) == start_config(p, r));
        crate::vm::spec_wview::lemma_wcopy_run(p, w, v, start_config(p, r), Seq::<ChoiceC>::empty(), n);
    }
}

/// A search's answers for a wide view's copy are its program's
/// ([`plan_view`]): over every view the block describes, each attempt the
/// code decided ends alike ([`lemma_wcopy_attempts`]); both are plain
/// (`spec_wview::lemma_plain_nl_view`), so no verb's answer is asked, and
/// neither has a lazy search, so no cut's. Without a `\R` (BT-R-utf,
/// #1784: with one, [`lemma_wcopy_searched_nl`]).
pub(crate) proof fn lemma_wcopy_searched(
    p: Program<u8>,
    w: Program<u8>,
    sub: Seq<u8>,
    at: int,
    blk0: Seq<int>,
    s: int,
    blk: Seq<int>,
    l: BtLayout,
)
    requires
        plan_view(p, w),
        crate::vm::spec_nl::nl_free(p),
        bt_searched(w, sub, at, blk0, s, blk, l),
        // BT-mark part 3: the copy sets no mark (a UTF program).
        !super::btskipn::mk(w),
    ensures
        bt_searched(p, sub, at, blk0, s, blk, l),
{
    crate::vm::spec_wview::lemma_wview_of(p, w);
    crate::vm::spec_wview::lemma_plain_nl_view(p, w);
    lemma_wcopy_attempts(p, w);
    lemma_wcopy_attempts_cv(p, w);
    assert(w.compile_options == p.compile_options && w.utf == p.utf);
    // BT-mark part 3: the copy sets no mark, nor does its program
    // (`lemma_wcopy_mk`), so it has no answer over the run with marks.
    lemma_wcopy_mk(p, w);
    reveal(mark_searched);
    assert forall|v: AttemptView<u8>|
        #![trigger view_fits(v, sub, blk0)]
        view_fits(v, sub, blk0) && utf_view(p, v, at, l.lay().bail) && !super::btskipn::mk(p) implies {
            let k = blk0[B_CALLS as int];
            let hi = blk0[B_HI as int];
            let q = blk[B_AT as int];
            &&& crate::vm::spec_nl::plain_nl(p) ==> s == 1 ==> at <= q <= hi && (forall|r: int| at <= r < q ==> #[trigger] fails_c(p, v, r, k))
                && finds_c(p, v, q, k, bt_found(l.lay(), blk))
            &&& crate::vm::spec_nl::plain_nl(p) ==> s == 3 ==> at <= q <= hi && forall|r: int| at <= r < q ==> #[trigger] fails_c(p, v, r, k)
            &&& crate::vm::spec_nl::plain_nl(p) ==> s == 0 ==> forall|r: int| at <= r <= hi ==> #[trigger] fails_c(p, v, r, k)
            &&& !crate::vm::spec_nl::plain_nl(p) && scs_call(l, blk0, v) ==> verb_searched(p, v, at, hi, k, s, q, bt_found(l.lay(), blk), vanswer(blk))
            &&& p.utf && crate::vm::spec_nl::plain_nl(p) && super::btutf::lazy_cut(p) ==> cut_searched(p, v, at, blk0, s, blk, l)
        } by {
        assert(utf_view(w, v, at, l.lay().bail));
        let k = blk0[B_CALLS as int];
        let hi = blk0[B_HI as int];
        let q = blk[B_AT as int];
        if crate::vm::spec_nl::plain_nl(p) {
            if s == 1 {
                assert(finds_c(w, v, q, k, bt_found(l.lay(), blk)));
            }
        } else if scs_call(l, blk0, v) {
            // BT-refu-wide-cv (#1924): a condition or a counted group,
            // over `vm_run_cv`.
            assert(verb_searched(w, v, at, hi, k, s, q, bt_found(l.lay(), blk), vanswer(blk)));
            if s == 1 {
                assert(ends_cv(w, v, q, k, Ended::Match(bt_found(l.lay(), blk))));
            }
            if s == 0 && vanswer(blk) is Some {
                let x = choose|x: int|
                    at <= x <= hi && (forall|r: int| at <= r < x ==> #[trigger] ends_cv(w, v, r, k, Ended::NoMatch))
                        && #[trigger] ends_cv(w, v, x, k, vanswer(blk)->0);
                assert(ends_cv(p, v, x, k, vanswer(blk)->0));
            }
        }
    }
}

/// The attempts of a plain view's copy are its program's over `vm_run_cv`
/// (BT-R-utf, #1784): `w` plain ([`plain_nl`]) while `p` may not be, `p`'s
/// lone `\R`s being `w`'s `NlWide`s. `vm_run_c(w)` is `vm_run_cv(w)`
/// (`spec::lemma_run_cv_c`: `w` has no verb, condition, counted group,
/// recursion, assertion condition or `(*ACCEPT)`, and the run ended), and
/// that is `vm_run_cv(p)` (`spec_wview::lemma_wcopy_run_cv`, whose `\R`
/// step is `spec_wview::lemma_nlw_step`).
proof fn lemma_wcopy_attempts_c_cv(p: Program<u8>, w: Program<u8>)
    requires
        plan_view(p, w),
        crate::vm::spec_nl::plain_nl(w),
    ensures
        forall|v: AttemptView<u8>, r: int, k: int| fails_c(w, v, r, k) ==> #[trigger] ends_cv(p, v, r, k, Ended::NoMatch),
        forall|v: AttemptView<u8>, r: int, k: int, fd: Found| finds_c(w, v, r, k, fd) ==> #[trigger] ends_cv(
            p,
            v,
            r,
            k,
            Ended::Match(fd),
        ),
{
    assert(crate::vm::spec::no_verb_stack(Seq::<ChoiceC>::empty()));
    assert forall|v: AttemptView<u8>, r: int, k: int| fails_c(w, v, r, k) implies #[trigger] ends_cv(p, v, r, k, Ended::NoMatch) by {
        let n = choose|n: nat| n <= k && #[trigger] vm_run_c(w, v, start_config(w, r), Seq::<ChoiceC>::empty(), n) == Some(
            None::<Found>,
        );
        assert(start_config(w, r) == start_config(p, r));
        crate::vm::spec::lemma_run_cv_c(w, v, start_config(w, r), Seq::<ChoiceC>::empty(), n);
        crate::vm::spec_wview::lemma_wcopy_run_cv(p, w, v, start_config(p, r), Seq::<ChoiceC>::empty(), n);
        assert(vm_run_cv(p, v, start_config(p, r), Seq::<ChoiceC>::empty(), n) == Some(Ended::NoMatch));
    }
    assert forall|v: AttemptView<u8>, r: int, k: int, fd: Found| finds_c(w, v, r, k, fd) implies #[trigger] ends_cv(
        p,
        v,
        r,
        k,
        Ended::Match(fd),
    ) by {
        let n = choose|n: nat| n <= k && #[trigger] vm_run_c(w, v, start_config(w, r), Seq::<ChoiceC>::empty(), n) == Some(
            Some(fd),
        );
        assert(start_config(w, r) == start_config(p, r));
        crate::vm::spec::lemma_run_cv_c(w, v, start_config(w, r), Seq::<ChoiceC>::empty(), n);
        crate::vm::spec_wview::lemma_wcopy_run_cv(p, w, v, start_config(p, r), Seq::<ChoiceC>::empty(), n);
        assert(vm_run_cv(p, v, start_config(p, r), Seq::<ChoiceC>::empty(), n) == Some(Ended::Match(fd)));
    }
}

/// A plain view's search answers for its program at one view, over
/// `vm_run_cv` and with no verb's outcome (BT-R-utf, #1784): `w`'s plain
/// answers ([`lemma_bt_searched_at`]) are `p`'s attempts' ends
/// ([`lemma_wcopy_attempts_c_cv`]). The code of a plain `w` is laid out
/// plain, so its status 0 carries no verb's word: it is every attempt
/// failing, the `None` outcome.
proof fn lemma_wcopy_plain_at(
    p: Program<u8>,
    w: Program<u8>,
    sub: Seq<u8>,
    at: int,
    blk0: Seq<int>,
    s: int,
    blk: Seq<int>,
    l: BtLayout,
    v: AttemptView<u8>,
)
    requires
        plan_view(p, w),
        crate::vm::spec_nl::plain_nl(w),
        bt_searched(w, sub, at, blk0, s, blk, l),
        // BT-mark part 3: the copy sets no mark (a UTF program).
        !super::btskipn::mk(w),
        view_fits(v, sub, blk0),
        utf_view(p, v, at, l.lay().bail),
    ensures
        verb_searched(
            p,
            v,
            at,
            blk0[B_HI as int],
            blk0[B_CALLS as int],
            s,
            blk[B_AT as int],
            bt_found(l.lay(), blk),
            None,
        ),
{
    assert(w.utf == p.utf);
    assert(utf_view(w, v, at, l.lay().bail));
    lemma_bt_searched_at(w, sub, at, blk0, s, blk, l, v);
    lemma_wcopy_attempts_c_cv(p, w);
    let k = blk0[B_CALLS as int];
    let q = blk[B_AT as int];
    if s == 1 {
        assert(finds_c(w, v, q, k, bt_found(l.lay(), blk)));
        assert(ends_cv(p, v, q, k, Ended::Match(bt_found(l.lay(), blk))));
    }
}

/// [`lemma_wcopy_plain_at`] over every view the block describes: a
/// search of a plain view's copy answers for its program, a `\R` of
/// which makes it not plain (BT-R-utf, #1784), as [`verb_searched`] with
/// no verb's outcome. What the C side reads of such a plan's status 0
/// (no verb's word: the code is laid out plain, from `w`).
pub(crate) proof fn lemma_wcopy_plain_searched(
    p: Program<u8>,
    w: Program<u8>,
    sub: Seq<u8>,
    at: int,
    blk0: Seq<int>,
    s: int,
    blk: Seq<int>,
    l: BtLayout,
)
    requires
        plan_view(p, w),
        crate::vm::spec_nl::plain_nl(w),
        bt_searched(w, sub, at, blk0, s, blk, l),
        !super::btskipn::mk(w),
    ensures
        forall|v: AttemptView<u8>|
            #![trigger view_fits(v, sub, blk0)]
            view_fits(v, sub, blk0) && utf_view(p, v, at, l.lay().bail) ==> verb_searched(
                p,
                v,
                at,
                blk0[B_HI as int],
                blk0[B_CALLS as int],
                s,
                blk[B_AT as int],
                bt_found(l.lay(), blk),
                None,
            ),
{
    assert forall|v: AttemptView<u8>|
        #![trigger view_fits(v, sub, blk0)]
        view_fits(v, sub, blk0) && utf_view(p, v, at, l.lay().bail) implies verb_searched(
            p,
            v,
            at,
            blk0[B_HI as int],
            blk0[B_CALLS as int],
            s,
            blk[B_AT as int],
            bt_found(l.lay(), blk),
            None,
        ) by {
        lemma_wcopy_plain_at(p, w, sub, at, blk0, s, blk, l, v);
    }
}

/// A view's copy that is not plain answers for its program that is not
/// either (BT-R-utf, #1784): a condition or a counted group with a lone
/// UTF `\R`, over `vm_run_cv` ([`lemma_wcopy_attempts_cv`]), the verb's
/// outcome the block carries as it is.
proof fn lemma_wcopy_cv_searched(
    p: Program<u8>,
    w: Program<u8>,
    sub: Seq<u8>,
    at: int,
    blk0: Seq<int>,
    s: int,
    blk: Seq<int>,
    l: BtLayout,
)
    requires
        plan_view(p, w),
        !crate::vm::spec_nl::plain_nl(w),
        !crate::vm::spec_nl::plain_nl(p),
        bt_searched(w, sub, at, blk0, s, blk, l),
        !super::btskipn::mk(w),
    ensures
        bt_searched(p, sub, at, blk0, s, blk, l),
{
    lemma_wcopy_attempts_cv(p, w);
    assert(w.utf == p.utf);
    // BT-mark part 3: the copy sets no mark, nor does its program
    // (`lemma_wcopy_mk`), so it has no answer over the run with marks.
    assert(mark_searched(p, sub, at, blk0, s, blk, l)) by {
        lemma_wcopy_mk(p, w);
        reveal(mark_searched);
    }
    assert forall|v: AttemptView<u8>|
        #![trigger view_fits(v, sub, blk0)]
        view_fits(v, sub, blk0) && utf_view(p, v, at, l.lay().bail) && scs_call(l, blk0, v) implies verb_searched(
            p,
            v,
            at,
            blk0[B_HI as int],
            blk0[B_CALLS as int],
            s,
            blk[B_AT as int],
            bt_found(l.lay(), blk),
            vanswer(blk),
        ) by {
        assert(utf_view(w, v, at, l.lay().bail));
        let k = blk0[B_CALLS as int];
        let hi = blk0[B_HI as int];
        let q = blk[B_AT as int];
        lemma_bt_searched_cv(w, sub, at, blk0, s, blk, l, v);
        if s == 1 {
            assert(ends_cv(w, v, q, k, Ended::Match(bt_found(l.lay(), blk))));
        }
        if s == 0 && vanswer(blk) is Some {
            let x = choose|x: int|
                at <= x <= hi && (forall|r: int| at <= r < x ==> #[trigger] ends_cv(w, v, r, k, Ended::NoMatch))
                    && #[trigger] ends_cv(w, v, x, k, vanswer(blk)->0);
            assert(ends_cv(p, v, x, k, vanswer(blk)->0));
        }
    }
}

/// [`lemma_wcopy_searched`] for a program with a lone UTF `\R`
/// ([`plan_view`], BT-R-utf, #1784). Without a `\R` it is that lemma.
/// With one, `p` is not plain ([`plain_nl`]) and the view, whose `NlWide`
/// is no `\R`, is plain or not as `p` is but for it:
/// - not plain (a condition or a counted group): `vm_run_cv(w)` is
///   `vm_run_cv(p)` ([`lemma_wcopy_cv_searched`]);
/// - plain: `vm_run_c(w)` is `vm_run_cv(w)` is `vm_run_cv(p)`
///   ([`lemma_wcopy_plain_searched`]), with no verb's outcome. The block's
///   `B_AT` after status 0 is not stated for plain code, so `p`'s answer
///   (`vanswer(blk)`) is the premise that it holds no verb's word. The C
///   side meets it by reading no verb's word of a plain plan's code: its
///   status 0 answers with [`nl_blk`]'s block ([`lemma_plan_searched`]).
pub(crate) proof fn lemma_wcopy_searched_nl(
    p: Program<u8>,
    w: Program<u8>,
    sub: Seq<u8>,
    at: int,
    blk0: Seq<int>,
    s: int,
    blk: Seq<int>,
    l: BtLayout,
)
    requires
        plan_view(p, w),
        bt_searched(w, sub, at, blk0, s, blk, l),
        crate::vm::spec_nl::plain_nl(w) && !crate::vm::spec_nl::plain_nl(p) && s == 0 ==> vanswer(blk) is None,
        // BT-mark part 3: the copy sets no mark (a UTF program).
        !super::btskipn::mk(w),
    ensures
        bt_searched(p, sub, at, blk0, s, blk, l),
{
    if crate::vm::spec_nl::nl_free(p) {
        lemma_wcopy_searched(p, w, sub, at, blk0, s, blk, l);
    } else {
        assert(!crate::vm::spec_nl::plain_nl(p));
        if crate::vm::spec_nl::plain_nl(w) {
            lemma_wcopy_plain_searched(p, w, sub, at, blk0, s, blk, l);
            assert(mark_searched(p, sub, at, blk0, s, blk, l)) by {
                lemma_wcopy_mk(p, w);
                reveal(mark_searched);
            }
            assert forall|v: AttemptView<u8>|
                #![trigger view_fits(v, sub, blk0)]
                view_fits(v, sub, blk0) && utf_view(p, v, at, l.lay().bail) && scs_call(l, blk0, v) implies verb_searched(
                    p,
                    v,
                    at,
                    blk0[B_HI as int],
                    blk0[B_CALLS as int],
                    s,
                    blk[B_AT as int],
                    bt_found(l.lay(), blk),
                    vanswer(blk),
                ) by {}
        } else {
            lemma_wcopy_cv_searched(p, w, sub, at, blk0, s, blk, l);
        }
    }
}

/// The block a code's status `s` answers with for a program that is
/// `plain` or not (BT-R-utf, #1784): `blk`, but for a status 0 of code
/// laid out plain (`!verbs`) for a program that is not (a lone UTF `\R`
/// the view gives as `NlWide`). Such code writes no verb's word, so the
/// C side reads none (`vm::bt::Bt::verbs`), and its status 0 answers
/// with `blk` with no verb's word in `B_AT` (`vanswer` is `None`): every
/// attempt no match ([`lemma_plan_searched`], [`lemma_nl_blk`]).
pub(crate) open spec fn nl_blk(verbs: bool, plain: bool, s: int, blk: Seq<int>) -> Seq<int> {
    if s == 0 && !verbs && !plain {
        blk.update(B_AT as int, 0)
    } else {
        blk
    }
}

/// What [`nl_blk`]'s block says: it is `blk` but for a status 0 of plain
/// code for a program that is not, whose verb's outcome is none, so
/// that status 0 ends as no match ([`verb_ended`]).
pub(crate) proof fn lemma_nl_blk(verbs: bool, plain: bool, s: int, blk: Seq<int>)
    requires
        blk.len() > B_AT,
    ensures
        s != 0 || verbs || plain ==> nl_blk(verbs, plain, s, blk) == blk,
        s == 0 && !verbs && !plain ==> verb_ended(nl_blk(verbs, plain, s, blk)) == Ended::NoMatch,
{
    if s == 0 && !verbs && !plain {
        assert(nl_blk(verbs, plain, s, blk)[B_AT as int] == 0);
        assert(vanswer(nl_blk(verbs, plain, s, blk)) is None);
    }
}

/// A plain program's status 0 states nothing of the block it returns
/// ([`bt_searched`]): it holds of any other block.
proof fn lemma_bt_searched_plain0(
    w: Program<u8>,
    sub: Seq<u8>,
    at: int,
    blk0: Seq<int>,
    blk: Seq<int>,
    blk2: Seq<int>,
    l: BtLayout,
)
    requires
        crate::vm::spec_nl::plain_nl(w),
        bt_searched(w, sub, at, blk0, 0, blk, l),
        // BT-mark part 3: no mark, so no answer over the run with marks.
        !super::btskipn::mk(w),
    ensures
        bt_searched(w, sub, at, blk0, 0, blk2, l),
{
    assert(mark_searched(w, sub, at, blk0, 0, blk2, l)) by {
        reveal(mark_searched);
    }
    assert forall|v: AttemptView<u8>|
        #![trigger view_fits(v, sub, blk0)]
        view_fits(v, sub, blk0) && utf_view(w, v, at, l.lay().bail) && !super::btskipn::mk(w) implies {
            let k = blk0[B_CALLS as int];
            let hi = blk0[B_HI as int];
            let q = blk2[B_AT as int];
            &&& crate::vm::spec_nl::plain_nl(w) ==> 0int == 1 ==> at <= q <= hi && (forall|r: int| at <= r < q ==> #[trigger] fails_c(w, v, r, k))
                && finds_c(w, v, q, k, bt_found(l.lay(), blk2))
            &&& crate::vm::spec_nl::plain_nl(w) ==> 0int == 3 ==> at <= q <= hi && forall|r: int| at <= r < q ==> #[trigger] fails_c(w, v, r, k)
            &&& crate::vm::spec_nl::plain_nl(w) ==> 0int == 0 ==> forall|r: int| at <= r <= hi ==> #[trigger] fails_c(w, v, r, k)
            &&& !crate::vm::spec_nl::plain_nl(w) && scs_call(l, blk0, v) ==> verb_searched(w, v, at, hi, k, 0, q, bt_found(l.lay(), blk2), vanswer(blk2))
            &&& w.utf && crate::vm::spec_nl::plain_nl(w) && super::btutf::lazy_cut(w) ==> cut_searched(w, v, at, blk0, 0, blk2, l)
        } by {
        if w.utf && super::btutf::lazy_cut(w) {
            assert(cut_searched(w, v, at, blk0, 0, blk, l));
            assert forall|f: int|
                #![trigger cut_fits(v, f)]
                cut_fits(v, f) && at <= f implies {
                    let cv = cut_view(v, f);
                    let k = blk0[B_CALLS as int];
                    let hi = blk0[B_HI as int];
                    forall|r: int| at <= r <= hi && r <= f ==> #[trigger] fails_c(w, cv, r, k)
                } by {}
        }
    }
}

/// What a plan's code answers for the program it is for (BT-R-utf,
/// #1784): `p` is the plan's program `w` or the program whose wide view's
/// copy `w` is ([`plan_view`]), and the code's [`bt_searched`] of `w`
/// is `p`'s over [`nl_blk`]'s block, its verbs `w`'s: the block itself
/// ([`lemma_wcopy_searched_nl`], whose premise on status 0 holds of
/// `nl_blk`'s, no verb's word in `B_AT`) but where plain code answers for
/// a program with a lone UTF `\R`, whose status 0 is then no match. The
/// step `vm::bt::run_bt`'s text (S-jit-9) names.
pub(crate) proof fn lemma_plan_searched(
    p: Program<u8>,
    w: Program<u8>,
    sub: Seq<u8>,
    at: int,
    blk0: Seq<int>,
    s: int,
    blk: Seq<int>,
    l: BtLayout,
)
    requires
        p == w || plan_view(p, w),
        bt_searched(w, sub, at, blk0, s, blk, l),
        blk.len() > B_AT,
        // BT-mark part 3: a view's copy sets no mark (a UTF program).
        p != w ==> !super::btskipn::mk(w),
    ensures
        bt_searched(
            p,
            sub,
            at,
            blk0,
            s,
            nl_blk(!crate::vm::spec_nl::plain_nl(w), crate::vm::spec_nl::plain_nl(p), s, blk),
            l,
        ),
{
    let nb = nl_blk(!crate::vm::spec_nl::plain_nl(w), crate::vm::spec_nl::plain_nl(p), s, blk);
    lemma_nl_blk(!crate::vm::spec_nl::plain_nl(w), crate::vm::spec_nl::plain_nl(p), s, blk);
    if s == 0 && crate::vm::spec_nl::plain_nl(w) && !crate::vm::spec_nl::plain_nl(p) {
        assert(p != w);
        lemma_bt_searched_plain0(w, sub, at, blk0, blk, nb, l);
        assert(nb[B_AT as int] == 0);
        assert(vanswer(nb) is None);
        lemma_wcopy_searched_nl(p, w, sub, at, blk0, s, nb, l);
    } else if p != w {
        lemma_wcopy_searched_nl(p, w, sub, at, blk0, s, blk, l);
    }
}

/// [`bt_searched`] at one view.
pub(crate) proof fn lemma_bt_searched_at<U: CodeUnit>(
    p: Program<U>,
    w: Seq<U>,
    at: int,
    blk0: Seq<int>,
    s: int,
    blk: Seq<int>,
    l: BtLayout,
    v: AttemptView<U>,
)
    requires
        bt_searched(p, w, at, blk0, s, blk, l),
        view_fits(v, w, blk0),
        utf_view(p, v, at, l.lay().bail),
        crate::vm::spec_nl::plain_nl(p),
        !super::btskipn::mk(p),
    ensures
        s == 1 ==> at <= blk[B_AT as int] <= blk0[B_HI as int] && (forall|r: int|
            at <= r < blk[B_AT as int] ==> #[trigger] fails_c(p, v, r, blk0[B_CALLS as int])) && finds_c(
            p,
            v,
            blk[B_AT as int],
            blk0[B_CALLS as int],
            bt_found(l.lay(), blk),
        ),
        s == 3 ==> at <= blk[B_AT as int] <= blk0[B_HI as int] && forall|r: int|
            at <= r < blk[B_AT as int] ==> #[trigger] fails_c(p, v, r, blk0[B_CALLS as int]),
        s == 0 ==> forall|r: int| at <= r <= blk0[B_HI as int] ==> #[trigger] fails_c(p, v, r, blk0[B_CALLS as int]),
        p.utf && super::btutf::lazy_cut(p) ==> cut_searched(p, v, at, blk0, s, blk, l),
{
}

/// [`bt_searched`] at one view, of a program with verbs (BT-verbs).
pub(crate) proof fn lemma_bt_searched_cv<U: CodeUnit>(
    p: Program<U>,
    w: Seq<U>,
    at: int,
    blk0: Seq<int>,
    s: int,
    blk: Seq<int>,
    l: BtLayout,
    v: AttemptView<U>,
)
    requires
        bt_searched(p, w, at, blk0, s, blk, l),
        view_fits(v, w, blk0),
        utf_view(p, v, at, l.lay().bail),
        !crate::vm::spec_nl::plain_nl(p),
        scs_call(l, blk0, v),
        !super::btskipn::mk(p),
    ensures
        verb_searched(
            p,
            v,
            at,
            blk0[B_HI as int],
            blk0[B_CALLS as int],
            s,
            blk[B_AT as int],
            bt_found(l.lay(), blk),
            vanswer(blk),
        ),
{
}

/// What a status 0 with the block `blk` says a program with verbs ended
/// with (BT-verbs): the verb's outcome the block carries
/// (`btnative::vanswer`), or no match.
pub(crate) closed spec fn verb_ended(blk: Seq<int>) -> Ended {
    match vanswer(blk) {
        Some(x) => x,
        None => Ended::NoMatch,
    }
}

/// [`lemma_bt_searched_cv`] for a search whose last start is its own
/// (the C API's attempt, `vm::bt::native_attempt`): status 1 is the
/// block's match of the attempt at `at`, and status 0 the attempt ending
/// with [`verb_ended`], each within the credit.
pub(crate) proof fn lemma_verb_searched_at<U: CodeUnit>(
    p: Program<U>,
    w: Seq<U>,
    at: int,
    blk0: Seq<int>,
    s: int,
    blk: Seq<int>,
    l: BtLayout,
    v: AttemptView<U>,
)
    requires
        bt_searched(p, w, at, blk0, s, blk, l),
        view_fits(v, w, blk0),
        utf_view(p, v, at, l.lay().bail),
        !crate::vm::spec_nl::plain_nl(p),
        scs_call(l, blk0, v),
        !super::btskipn::mk(p),
        blk0[B_HI as int] == at,
    ensures
        s == 1 ==> ends_cv(p, v, at, blk0[B_CALLS as int], Ended::Match(bt_found(l.lay(), blk))),
        s == 0 ==> ends_cv(p, v, at, blk0[B_CALLS as int], verb_ended(blk)),
{
    let k = blk0[B_CALLS as int];
    lemma_bt_searched_cv(p, w, at, blk0, s, blk, l, v);
    if s == 1 {
        assert(blk[B_AT as int] == at);
    } else if s == 0 && vanswer(blk) is Some {
        let x = choose|x: int|
            at <= x <= at && (forall|r: int| at <= r < x ==> #[trigger] ends_cv(p, v, r, k, Ended::NoMatch)) && #[trigger] ends_cv(
                p,
                v,
                x,
                k,
                vanswer(blk)->0,
            );
        assert(x == at);
    }
}

/// [`lemma_bt_searched_cv`] for a search over the starts `at` to
/// `B_HI` (#2484, route A of #2302 cut I): status 1 is the block's match
/// of the attempt at `q` (the block's `B_AT`), every attempt from `at`
/// before it ending with no match; status 3 the same failures before
/// `q`; and status 0 with no verb's outcome in the block every attempt
/// from `at` to `B_HI` ending with no match. Each attempt ends within
/// the credit. A status 0 with a verb's outcome names no start, so it
/// is left out: such a search answers nothing here.
pub(crate) proof fn lemma_verb_searched_range<U: CodeUnit>(
    p: Program<U>,
    w: Seq<U>,
    at: int,
    blk0: Seq<int>,
    s: int,
    blk: Seq<int>,
    l: BtLayout,
    v: AttemptView<U>,
)
    requires
        bt_searched(p, w, at, blk0, s, blk, l),
        view_fits(v, w, blk0),
        utf_view(p, v, at, l.lay().bail),
        !crate::vm::spec_nl::plain_nl(p),
        scs_call(l, blk0, v),
        !super::btskipn::mk(p),
    ensures
        s == 1 ==> at <= blk[B_AT as int] <= blk0[B_HI as int] && (forall|r: int|
            at <= r < blk[B_AT as int] ==> #[trigger] ends_cv(p, v, r, blk0[B_CALLS as int], Ended::NoMatch)) && ends_cv(
            p,
            v,
            blk[B_AT as int],
            blk0[B_CALLS as int],
            Ended::Match(bt_found(l.lay(), blk)),
        ),
        s == 3 ==> at <= blk[B_AT as int] <= blk0[B_HI as int] && forall|r: int|
            at <= r < blk[B_AT as int] ==> #[trigger] ends_cv(p, v, r, blk0[B_CALLS as int], Ended::NoMatch),
        s == 0 && vanswer(blk) is None ==> verb_ended(blk) == Ended::NoMatch && forall|r: int|
            at <= r <= blk0[B_HI as int] ==> #[trigger] ends_cv(p, v, r, blk0[B_CALLS as int], Ended::NoMatch),
{
    lemma_bt_searched_cv(p, w, at, blk0, s, blk, l, v);
    reveal(verb_ended);
}

/// What the code's status 0 says of a program with verbs (BT-verbs), as
/// an attempt's outcome: [`verb_ended`] of the block, whose `B_AT` holds
/// 2^63 plus 1 for `(*COMMIT)`, 2 or 4 for `(*PRUNE)` or `(*THEN)`, 3 for
/// `(*SKIP)` (with the position to skip to in `B_END`), and anything else
/// for no match. `None` for a skip past the subject's `len` units, which
/// the run never gives: the VM then runs the attempt. Cold and out of
/// line: only a verb program's code takes it.
#[cold]
#[inline(never)]
pub(crate) fn verb_outcome(block: &Vec<u64>, len: usize) -> (r: Option<crate::vm::exec::Outcome>)
    requires
        block@.len() > B_AT,
    ensures
        r matches Some(o) ==> crate::vm::exec::ended_out(o) && crate::vm::exec::outcome_ended(o) == verb_ended(
            u64s(block@),
        ),
{
    let w = block[B_AT as usize];
    proof {
        assert(u64s(block@)[B_AT as int] == w as int);
        assert(u64s(block@)[B_END as int] == block@[B_END as int] as int);
    }
    if w == 0x8000_0000_0000_0001 {
        Some(Outcome::Commit)
    } else if w == 0x8000_0000_0000_0002 || w == 0x8000_0000_0000_0004 {
        Some(Outcome::Prune)
    } else if w == 0x8000_0000_0000_0003 {
        let t = block[B_END as usize];
        if t <= len as u64 {
            Some(Outcome::Skip { to: t as usize })
        } else {
            None
        }
    } else {
        Some(Outcome::NoMatch)
    }
}

/// A mark word as the match state keeps it (BT-mark part 3): `u64::MAX`
/// none, a word up to `u32::MAX` that name's offset, and `None` for any
/// other word (the caller bails).
fn mark_word(w: u64) -> (r: Option<Option<u32>>)
    ensures
        r matches Some(m) ==> crate::vm::spec::enc(m) == super::btnative::dec_mark(w as int),
        r is None <==> (w != u64::MAX && w > u32::MAX as u64),
{
    if w == u64::MAX {
        assert(super::btnative::dec_mark(w as int) == 0);
        proof {
            crate::vm::spec::lemma_enc(None);
        }
        Some(None)
    } else if w <= u32::MAX as u64 {
        let n = w as u32;
        assert(super::btnative::dec_mark(w as int) == w as int + 1);
        proof {
            crate::vm::spec::lemma_enc(Some(n));
        }
        Some(Some(n))
    } else {
        None
    }
}

/// The marks of a block of a plan with the mark's words (BT-mark part
/// 3), as the match state keeps them: the mark variable's and
/// `B_LAST`'s ([`bt_marks`]), or `None` for a word that is no mark's
/// (the caller bails). Cold and out of line: only a mark program's code
/// takes it.
#[cold]
#[inline(never)]
pub(crate) fn mark_words(block: &Vec<u64>, plan: &BtPlan) -> (r: Option<(Option<u32>, Option<u32>)>)
    requires
        plan.spec_lay().lay().mark,
        block@.len() == d0(plan.spec_lay().lay()) + plan.spec_lay().lay().data.len(),
    ensures
        r matches Some((m, x)) ==> crate::vm::spec::enc(m) == bt_marks(plan.spec_lay().lay(), u64s(block@)).mark
            && crate::vm::spec::enc(x) == bt_marks(plan.spec_lay().lay(), u64s(block@)).last,
{
    plan.lemma_sizes();
    let l = plan.lay();
    let vm = (V0 + l.nslots + l.nregs + 1) as usize;
    proof {
        let ll = plan.spec_lay().lay();
        assert(u64s(block@)[vmark(ll)] == block@[vm as int] as int);
        assert(u64s(block@)[blast(ll)] == block@[vm + 1] as int);
    }
    match mark_word(block[vm]) {
        Some(m) => match mark_word(block[vm + 1]) {
            Some(x) => Some((m, x)),
            None => None,
        },
        None => None,
    }
}

/// The instructions `is` are the words `ws`: one per word, each a form of
/// the backtracking profile (`check::wf_bt`) that encodes to its word
/// (`check::enc`).
pub open spec fn words_bt(ws: Seq<u32>, is: Seq<Insn>) -> bool {
    &&& is.len() == ws.len()
    &&& forall|pc: int| 0 <= pc < ws.len() ==> wf_bt(#[trigger] is[pc]) && enc(is[pc]) == ws[pc]
}

/// A run of the instructions `is` as S-jit-2's model runs them with
/// memory (`btsim::exec_b`): from the entry the backtracking ABI gives
/// (`btcheck::entry_bt` of the place `e`: the window `w` at x0 and its
/// length in x1, the position `at` in x2, the block at x3, the frame
/// region empty at x4 and x6 with its limit in x7 under
/// `btcheck::premise`, the class map at x5), the block's words `blk0`, the
/// window, the class map's first 256 bytes and the 64 bytes past them (the
/// vector skip's constants) as the memory the code reads, and room for the
/// region's words (`btrun::sized_b`), to a `ret` in `k` steps with status `s` in x0 and the block `blk`.
pub(crate) open spec fn bt_run_from(
    is: Seq<Insn>,
    sh: Shape,
    cls: Seq<u8>,
    w: Seq<u8>,
    at: int,
    blk0: Seq<int>,
    s: int,
    blk: Seq<int>,
    e: BtEnv,
    c0: Bm,
    mem: BMem,
    k: nat,
) -> bool {
    &&& entry_bt(c0.m, e)
    &&& sized_b(c0, mem, e, sh)
    &&& e.len == w.len()
    &&& c0.m.x[2] == at
    &&& mem.subj == w
    &&& mem.cls == cls.subrange(0, 256)
    &&& mem.vk == cls.subrange(256, 320)
    &&& mem.fold == cls.subrange(320, 576)
    &&& c0.blk == blk0
    &&& forall|i: int| 0 <= i < c0.fr.len() ==> 0 <= #[trigger] c0.fr[i] < m64()
    &&& exec_b(is, c0, mem, k) matches Some(d) && fin(is, d) && d.m.x[0] == s && d.blk == blk
}

/// S-jit-2's model of a call of the words `ws` (the hardware ran them as
/// it does, which `exec::pages_call_bt`, S-jit-3, ensures): for the
/// instructions the words are ([`words_bt`]), a run from the ABI's entry
/// with the window `w`, the position `at`, the block `blk0` and the class
/// map `cls` that returned status `s` and the block `blk`
/// ([`bt_run_from`]).
pub closed spec fn bt_ran(
    ws: Seq<u32>,
    sh: Shape,
    cls: Seq<u8>,
    w: Seq<u8>,
    at: int,
    blk0: Seq<int>,
    s: int,
    blk: Seq<int>,
) -> bool {
    forall|is: Seq<Insn>|
        #[trigger] words_bt(ws, is) ==> exists|e: BtEnv, c0: Bm, mem: BMem, k: nat|
            #[trigger] bt_run_from(is, sh, cls, w, at, blk0, s, blk, e, c0, mem, k)
}

/// [`bt_ran`] from its body: a run ([`bt_run_from`]) of every instruction
/// sequence the words are (the neutral layer's `op::bt::lemma_bt_ran`).
pub(crate) proof fn lemma_bt_ran_of(
    ws: Seq<u32>,
    sh: Shape,
    cls: Seq<u8>,
    w: Seq<u8>,
    at: int,
    blk0: Seq<int>,
    s: int,
    blk: Seq<int>,
)
    requires
        forall|is: Seq<Insn>|
            #[trigger] words_bt(ws, is) ==> exists|e: BtEnv, c0: Bm, mem: BMem, k: nat|
                #[trigger] bt_run_from(is, sh, cls, w, at, blk0, s, blk, e, c0, mem, k),
    ensures
        bt_ran(ws, sh, cls, w, at, blk0, s, blk),
{
}

/// [`bt_block0`]'s variables: the state the attempt at `at` starts in
/// (`start_config`), for a program `bt_code` holds the templates of.
proof fn lemma_block0_vars(l: BtLayout, blk: Seq<int>, at: int, p: Program<u8>, is: Seq<Insn>)
    requires
        bt_block0(l, blk, at),
        bt_code(is, p, l.lay()),
        0 <= at < 0x8000_0000_0000_0000,
    ensures
        // BT-mark part 3: `B_LAST` holds the call's last mark.
        l.lay().mark ==> super::btnative::blast_ok(blk, l.lay(), super::btnative::dec_mark(blk[blast(l.lay())])),
        l.lay().skip.len() == 0 ==> vars_enc(blk, l.lay(), start_config(p, at)),
        data_in(blk, l.lay()),
        forall|j: int| 0 <= j < blk.len() ==> 0 <= #[trigger] blk[j] < m64(),
        blk[B_NOTEMPTY as int] <= 1 && blk[B_NOTEMPTY_ATSTART as int] <= 1 && blk[B_ENDANCHORED as int] <= 1,
        blk[B_NOTBOL as int] <= 1 && blk[B_NOTEOL as int] <= 1,
        V0 <= blk.len(),
{
    let ll = l.lay();
    let c = start_config(p, at);
    if ll.skip.len() == 0 {
        assert forall|j: int| 0 <= j < ll.nslots implies #[trigger] blk[V0 + j] == enc_slot(c.slots[j]) by {
            assert(blk.subrange(V0 as int, V0 + ll.nslots)[j] == unset_word());
        }
        assert forall|r: int| 0 <= r < ll.nregs implies #[trigger] blk[V0 + ll.nslots + r] == c.regs[r] by {
            assert(blk.subrange(V0 + ll.nslots, vstart(ll))[r] == 0);
        }
    }
    assert forall|j: int| 0 <= j < ll.data.len() implies #[trigger] blk[d0(ll) + j] == ll.data[j] by {
        assert(blk.subrange(d0(ll), d0(ll) + ll.data.len())[j] == ll.data[j]);
    }
    if ll.mark {
        let w = blk[blast(ll)];
        assert(super::btrun::enc_mark(super::btnative::dec_mark(w)) == w);
        reveal(super::btnative::blast_ok);
    }
}

/// An attempt of `nonutf(p)` (the code's program) within `n` steps is one
/// of `p` within `k`, for `n <= k`: the same program outside UTF mode; a
/// UTF program over a view whose every unit from the one before `at` on
/// is below 0x80 (`btutf::lemma_run_ascii`), without `rd`; or, with `rd`,
/// a UTF program over a view whose floor is at most `at`, whose run read
/// below 0x80 (`btutf::lemma_run_view`), or that failed at a start the
/// skip of an ASCII-led program steps over (`btskip::lemma_led_rejects`).
proof fn lemma_attempt_c(p: Program<u8>, v: AttemptView<u8>, at: int, r: int, n: int, k: int, fd: Option<Found>, rd: bool)
    requires
        p.utf ==> super::btutfg::anchors_okg(p),
        p.utf && !rd ==> anchors_ok(p),
        p.insts@.len() < 0x1000,
        utf_view(p, v, at, rd),
        0 <= v.floor,
        0 <= at <= r <= v.s.len(),
        n <= k,
        exists|m: nat|
            m <= n && #[trigger] vm_run_c(nonutf(p), v, start_config(p, r), Seq::<ChoiceC>::empty(), m) == Some(fd) && (rd
                ==> reads_ascii(nonutf(p), v, start_config(p, r), Seq::<ChoiceC>::empty(), m) || (fd is None && led_b(nonutf(p), v, r))),
    ensures
        fd matches Some(f) ==> finds_c(p, v, r, k, f),
        fd is None ==> fails_c(p, v, r, k),
{
    let m = choose|m: nat|
        m <= n && #[trigger] vm_run_c(nonutf(p), v, start_config(p, r), Seq::<ChoiceC>::empty(), m) == Some(fd) && (rd
            ==> reads_ascii(nonutf(p), v, start_config(p, r), Seq::<ChoiceC>::empty(), m) || (fd is None && led_b(nonutf(p), v, r)));
    let st = Seq::<ChoiceC>::empty();
    if p.utf && !rd {
        assert(crate::linear::native::btutf::places_ok(start_config(p, r), st));
        assert(crate::linear::native::btutf::places_le(start_config(p, r), st, v.s.len() as int));
        assert(crate::linear::native::btutf::places_ge(p, start_config(p, r), st, at));
        lemma_run_ascii(p, v, start_config(p, r), st, m, at);
    } else if p.utf && !reads_ascii(nonutf(p), v, start_config(p, r), st, m) {
        // A start the skip of an ASCII-led program stepped over at a unit
        // at or above 0x80: the attempt fails at its first unit test in
        // UTF mode too.
        assert(start_config(p, r).pc == 0);
        lemma_led_rejects(p, v, v, start_config(p, r), m);
    } else if p.utf {
        // The code read below 0x80:
        // the read-set theorem (`btutf::lemma_run_view`), from a start at
        // or past the floor, with no choice point yet.
        assert(crate::linear::native::btutf::frames_ok(nonutf(p), v.s, st));
        assert(crate::linear::native::btutf::places_ge(p, start_config(p, r), st, v.floor));
        lemma_run_view(p, v, start_config(p, r), st, m);
    } else {
        assert(nonutf(p) == p);
    }
    assert(vm_run_c(p, v, start_config(p, r), Seq::<ChoiceC>::empty(), m) == Some(fd));
}

/// An attempt [`fails_within`] or [`finds_within`] states, over
/// `vm_run_cs`, of a program with no verb: the same attempt of
/// `vm_run_c` (`spec::lemma_run_cs_c`), the premise of
/// [`lemma_attempt_c`].
proof fn lemma_within_c(p: Program<u8>, v: AttemptView<u8>, r: int, n: int, rd: bool, ctx: Seq<int>, fd: Option<Found>)
    requires
        plain(nonutf(p)),
        crate::vm::spec::no_sr(nonutf(p)),
        crate::vm::spec::no_nl(nonutf(p)),
        crate::vm::nlrep::nlw_free(nonutf(p)),
        crate::vm::spec::no_co(nonutf(p)),
        fd is None ==> fails_within(nonutf(p), v, r, n, rd, ctx),
        fd matches Some(f) ==> finds_within(nonutf(p), v, r, n, f, rd, ctx),
    ensures
        exists|m: nat|
            m <= n && #[trigger] vm_run_c(nonutf(p), v, start_config(p, r), Seq::<ChoiceC>::empty(), m) == Some(fd) && (rd
                ==> reads_ascii(nonutf(p), v, start_config(p, r), Seq::<ChoiceC>::empty(), m) || (fd is None && led_b(nonutf(p), v, r))),
{
    let q = nonutf(p);
    let st = Seq::<ChoiceC>::empty();
    assert(start_config(q, r) == start_config(p, r));
    if let Some(f) = fd {
        let m = choose|m: nat|
            m <= n && #[trigger] vm_run_cs(q, ctx, v, start_config(q, r), st, m) == Some(Ended::Match(f)) && (rd ==> reads_ascii(
                q,
                v,
                start_config(q, r),
                st,
                m,
            ));
        lemma_run_cs_c(q, ctx, v, start_config(q, r), st, m);
        assert(vm_run_c(q, v, start_config(p, r), st, m) == Some(fd));
    } else {
        let m = choose|m: nat|
            m <= n && #[trigger] vm_run_cs(q, ctx, v, start_config(q, r), st, m) == Some(Ended::NoMatch) && (rd ==> reads_ascii(
                q,
                v,
                start_config(q, r),
                st,
                m,
            ) || led_b(q, v, r));
        lemma_run_cs_c(q, ctx, v, start_config(q, r), st, m);
        assert(vm_run_c(q, v, start_config(p, r), st, m) == Some(fd));
    }
}

/// [`lemma_attempt_c`] over the view cut at a first fragment's end `f`
/// (#835): an attempt of `nonutf(p)` at `r`, at most `f`, within `n`
/// steps, whose reads are below 0x80, is the same run over the cut view
/// (`btcut::lemma_run_cut`) and so one of `p` there within `k`
/// (`btutf::lemma_run_view`); one that failed at a start the skip of an
/// ASCII-led program steps over fails there too, the unit at its start
/// at or above 0x80 or past the cut (`btskip::lemma_led_rejects`).
proof fn lemma_attempt_cut(p: Program<u8>, v: AttemptView<u8>, at: int, r: int, n: int, k: int, fd: Option<Found>, f: int)
    requires
        super::btutfg::anchors_okg(p),
        super::btutf::lazy_cut(p),
        p.utf,
        p.insts@.len() < 0x1000,
        0 <= v.floor <= at <= r <= f,
        cut_fits(v, f),
        n <= k,
        exists|m: nat|
            m <= n && #[trigger] vm_run_c(nonutf(p), v, start_config(p, r), Seq::<ChoiceC>::empty(), m) == Some(fd) && (
            reads_ascii(nonutf(p), v, start_config(p, r), Seq::<ChoiceC>::empty(), m) || (fd is None && led_b(nonutf(p), v, r))),
    ensures
        fd matches Some(x) ==> finds_c(p, cut_view(v, f), r, k, x),
        fd is None ==> fails_c(p, cut_view(v, f), r, k),
{
    let m = choose|m: nat|
        m <= n && #[trigger] vm_run_c(nonutf(p), v, start_config(p, r), Seq::<ChoiceC>::empty(), m) == Some(fd) && (
        reads_ascii(nonutf(p), v, start_config(p, r), Seq::<ChoiceC>::empty(), m) || (fd is None && led_b(nonutf(p), v, r)));
    let st = Seq::<ChoiceC>::empty();
    let q = nonutf(p);
    let c0 = start_config(p, r);
    let cv = cut_view(v, f);
    super::btutfg::lemma_okg_nonutf(p);
    assert(nonutf(p).compile_options == p.compile_options);
    if reads_ascii(q, v, c0, st, m) {
        assert(super::btutf::places_le(c0, st, f));
        super::btcut::lemma_run_cut(q, v, f, c0, st, m);
        assert(super::btutf::frames_ok(q, cv.s, st));
        assert(super::btutf::places_ge(p, c0, st, cv.floor));
        lemma_run_view(p, cv, c0, st, m);
    } else {
        assert(c0.pc == 0);
        lemma_led_rejects(p, cv, v, c0, m);
    }
    assert(vm_run_c(p, cv, c0, st, m) == Some(fd));
}

/// One decided attempt at `r`, at most `f`, over the view cut at `f`
/// ([`cut_searched`], #835): with the bail class, the cut's
/// [`lemma_attempt_cut`]; over a view whose units from `at - 1` on are
/// below 0x80, the only such end is the window's, where the cut view is
/// the view ([`lemma_attempt_c`]).
proof fn lemma_cut_one(p: Program<u8>, v: AttemptView<u8>, at: int, r: int, n: int, k: int, fd: Option<Found>, f: int, bail: bool)
    requires
        super::btutfg::anchors_okg(p),
        super::btutf::lazy_cut(p),
        !bail ==> anchors_ok(p),
        p.utf,
        p.insts@.len() < 0x1000,
        0 <= v.floor,
        0 <= at <= r <= f,
        cut_fits(v, f),
        n <= k,
        utf_view(p, v, at, bail),
        exists|m: nat|
            m <= n && #[trigger] vm_run_c(nonutf(p), v, start_config(p, r), Seq::<ChoiceC>::empty(), m) == Some(fd) && (bail
                ==> reads_ascii(nonutf(p), v, start_config(p, r), Seq::<ChoiceC>::empty(), m) || (fd is None && led_b(nonutf(p), v, r))),
    ensures
        fd matches Some(x) ==> finds_c(p, cut_view(v, f), r, k, x),
        fd is None ==> fails_c(p, cut_view(v, f), r, k),
{
    if bail && v.floor <= at {
        lemma_attempt_cut(p, v, at, r, n, k, fd, f);
    } else {
        // No unit at or above 0x80 from `at` on: the cut is at the end.
        if f < v.s.len() {
            assert(v.s[f].spec_value() < 0x80);
        }
        assert(cut_view(v, f).s =~= v.s);
        assert(cut_view(v, f) == v);
        lemma_attempt_c(p, v, at, r, n, k, fd, bail);
    }
}

/// The search's answers over the view `v` ([`searched`] of `nonutf(p)`)
/// hold over the view cut at each first fragment's end at or past `at`
/// ([`cut_searched`], #835), an attempt at a time ([`lemma_cut_one`]).
#[verifier::spinoff_prover]
proof fn lemma_cut_answers(
    p: Program<u8>,
    v: AttemptView<u8>,
    at: int,
    n: int,
    s: int,
    blk0: Seq<int>,
    blk: Seq<int>,
    l: BtLayout,
)
    requires
        super::btutfg::anchors_okg(p),
        super::btutf::lazy_cut(p),
        !l.lay().bail ==> anchors_ok(p),
        p.utf,
        p.insts@.len() < 0x1000,
        0 <= v.floor,
        0 <= at,
        blk0.len() > B_HI && blk0.len() > B_CALLS && blk.len() > B_AT,
        n <= blk0[B_CALLS as int],
        utf_view(p, v, at, l.lay().bail),
        searched(nonutf(p), v, at, blk0[B_HI as int], n, s, blk[B_AT as int], bt_found(l.lay(), blk), l.lay().bail, l.lay().ctx, vans(l.lay(), blk)),
        plain(nonutf(p)),
        crate::vm::spec::no_sr(nonutf(p)),
        crate::vm::spec::no_nl(nonutf(p)),
        crate::vm::nlrep::nlw_free(nonutf(p)),
        crate::vm::spec::no_co(nonutf(p)),
        s == 0 || s == 1 || s == 3,
    ensures
        cut_searched(p, v, at, blk0, s, blk, l),
{
    let q = nonutf(p);
    let ll = l.lay();
    let kk = blk0[B_CALLS as int];
    let hi = blk0[B_HI as int];
    let x = blk[B_AT as int];
    let fd = bt_found(ll, blk);
    if s == 0 {
        lemma_no_vans(q, v, at, hi, n, x, fd, ll.bail, ll.ctx, vans(ll, blk));
    }
    assert forall|f: int| #[trigger] cut_fits(v, f) && at <= f implies {
        let cv = cut_view(v, f);
        &&& s == 1 && x <= f ==> (forall|r: int| at <= r < x ==> #[trigger] fails_c(p, cv, r, kk)) && finds_c(p, cv, x, kk, fd)
        &&& s == 3 ==> forall|r: int| at <= r < x && r <= f ==> #[trigger] fails_c(p, cv, r, kk)
        &&& s == 0 ==> forall|r: int| at <= r <= hi && r <= f ==> #[trigger] fails_c(p, cv, r, kk)
    } by {
        let cv = cut_view(v, f);
        if s == 1 && x <= f {
            assert forall|r: int| at <= r < x implies #[trigger] fails_c(p, cv, r, kk) by {
                assert(fails_within(q, v, r, n, ll.bail, ll.ctx));
                assert(start_config(q, r) == start_config(p, r));
                lemma_within_c(p, v, r, n, ll.bail, ll.ctx, None);
                lemma_cut_one(p, v, at, r, n, kk, None, f, ll.bail);
            }
            assert(finds_within(q, v, x, n, fd, ll.bail, ll.ctx));
            assert(start_config(q, x) == start_config(p, x));
            lemma_within_c(p, v, x, n, ll.bail, ll.ctx, Some(fd));
            lemma_cut_one(p, v, at, x, n, kk, Some(fd), f, ll.bail);
        }
        if s == 3 {
            assert forall|r: int| at <= r < x && r <= f implies #[trigger] fails_c(p, cv, r, kk) by {
                assert(fails_within(q, v, r, n, ll.bail, ll.ctx));
                assert(start_config(q, r) == start_config(p, r));
                lemma_within_c(p, v, r, n, ll.bail, ll.ctx, None);
                lemma_cut_one(p, v, at, r, n, kk, None, f, ll.bail);
            }
        }
        if s == 0 {
            assert forall|r: int| at <= r <= hi && r <= f implies #[trigger] fails_c(p, cv, r, kk) by {
                assert(fails_within(q, v, r, n, ll.bail, ll.ctx));
                assert(start_config(q, r) == start_config(p, r));
                lemma_within_c(p, v, r, n, ll.bail, ll.ctx, None);
                lemma_cut_one(p, v, at, r, n, kk, None, f, ll.bail);
            }
        }
    }
}

/// JS3' for the call (BT1b-ii's `btnative::lemma_bt_native`): code
/// `bt_program_code` accepted for `p`, which the hardware ran as S-jit-2's
/// model runs it ([`bt_ran`]) from a block [`bt_block0`] describes, with
/// the layout's class map, over a window of at most `isize::MAX` units
/// whose length is at least the last start, and which returned status 0,
/// 1 or 3, answers the search as the state model's attempts within the
/// credit word's steps each ([`bt_searched`]). The one call is in the C
/// API (`exec::BtMap::run`).
pub proof fn lemma_bt_native(
    ws: Seq<u32>,
    p: Program<u8>,
    sh: Shape,
    l: BtLayout,
    cls: Seq<u8>,
    w: Seq<u8>,
    at: int,
    blk0: Seq<int>,
    s: int,
    blk: Seq<int>,
)
    requires
        bt_program_code(ws, p, sh, l),
        cls.len() == 576,
        cls.subrange(0, 256) == l.cls@,
        cls.subrange(256, 320) == bt_vk(l),
        cls.subrange(320, 576) == l.fold@,
        0 <= at <= w.len(),
        w.len() <= isize::MAX,
        bt_block0(l, blk0, at),
        calls_ok(l, blk0),
        blk0[B_HI as int] <= w.len(),
        bt_ran(ws, sh, cls, w, at, blk0, s, blk),
        s == 0 || s == 1 || s == 3,
    ensures
        bt_searched(p, w, at, blk0, s, blk, l),
{
    lemma_bt_program_code_insns(ws, p, sh, l);
    let is = choose|is: Seq<Insn>| bt_program_insns(ws, is, p, sh, l);
    lemma_bt_program_insns(ws, is, p, sh, l);
    let fs = choose|fs: Seq<Facts>| cert_bt(ws, is, fs, sh);
    assert(words_bt(ws, is));
    let (e, c0, mem, k) = choose|e: BtEnv, c0: Bm, mem: BMem, k: nat|
        bt_run_from(is, sh, cls, w, at, blk0, s, blk, e, c0, mem, k);
    lemma_bt_native_is(ws, is, p, sh, l, cls, w, at, blk0, s, blk, e, c0, mem, k);
}

/// BT-grp-ur (#2149): a UTF program of [`vm::bt::utf_looks`] with
/// recursion, whose single-unit newlines and caseless backreferences
/// `btutf::anchors_okc` carries, is one of `btutfg::anchors_okg`: its
/// lookarounds are one-step ones or groups (an assertion condition is
/// taken only with no recursion), for `btutf_rec::cv_okr`.
proof fn lemma_utf_okg_rec(p: Program<u8>)
    requires
        p.utf,
        crate::vm::bt::utf_looks(p),
        anchors_okc(p),
        !crate::vm::spec::no_recurse(p),
    ensures
        super::btutfg::anchors_okg(p),
{
    assert forall|j: int| 0 <= j < p.insts@.len() implies (#[trigger] p.insts@[j] is LookStart
        ==> super::btutf::look1_utf_at(p, j) || crate::vm::spec::look_g_at(p, j)) by {}
}

/// BT-verbs-ur (#2171): a UTF program of [`vm::bt::utf_looks`] with
/// recursion, whose layout's calls `btrecurse::recs_ok` admits, is one of
/// `btutf_rec::cv_okr`: its verbs are unnamed `(*ACCEPT)`s and verbs
/// `spec::verb_kind` names (`btutf::verbs_ur` with recursion), and those
/// are the ones `spec::rv_verbs` admits (`btrecurse::lemma_rec_rv`, of
/// the code's program `nonutf(p)`, whose instructions are `p`'s). Its
/// callout points are `cv_okr`'s too (BT-callout-ur, #2332).
proof fn lemma_utf_cvr(p: Program<u8>, ll: BtLay)
    requires
        p.utf,
        crate::vm::bt::utf_looks(p),
        anchors_okc(p),
        !crate::vm::spec::no_recurse(p),
        super::btrecurse::recs_ok(nonutf(p), ll),
        // BT-recurse-then (#2423): the bail class, so no `spec_rt::rt_ok`
        // admission (`btrecurse::rec_adm`).
        ll.bail,
        forall|j: int|
            0 <= j < p.insts@.len() ==> (#[trigger] p.insts@[j] is Verb ==> super::btutf::verbs_ur(p)) && (p.insts@[j] is ScriptRun
                ==> crate::vm::spec::no_recurse(p)) && !(p.insts@[j] is ExtGrapheme) && !(p.insts@[j] is AnyNewline)
            // VS-nlw-rep: nor a repeated `NlWide`.
            && !(p.insts@[j] is NlWide && j > 0 && p.insts@[j - 1] is RepeatOne),
    ensures
        cv_okr(p),
{
    let q = nonutf(p);
    assert(q.insts == p.insts);
    assert(!crate::vm::spec::no_recurse(q)) by {
        let k = choose|k: int| 0 <= k < p.insts@.len() && crate::vm::spec::recurse_inst(#[trigger] p.insts@[k]);
        assert(q.insts@[k] == p.insts@[k]);
    }
    super::btrecurse::lemma_rec_split(q, ll);
    super::btrecurse::lemma_rec_rv(q, ll);
    super::btutf_rec::lemma_rv_insts(q, p);
    lemma_utf_okg_rec(p);
    assert(!super::btutf::verbs_u(p));
}

/// [`lemma_bt_native`] for one run of the named instructions the words
/// are ([`bt_program_insns`]): what a theorem over one run of the
/// operations the emitter placed (`op::bt::lemma_bt_native_of`) needs,
/// with no other instruction sequence the words could be.
#[verifier::spinoff_prover]
pub(crate) proof fn lemma_bt_native_is(
    ws: Seq<u32>,
    is: Seq<Insn>,
    p: Program<u8>,
    sh: Shape,
    l: BtLayout,
    cls: Seq<u8>,
    w: Seq<u8>,
    at: int,
    blk0: Seq<int>,
    s: int,
    blk: Seq<int>,
    e: BtEnv,
    c0: Bm,
    mem: BMem,
    k: nat,
)
    requires
        bt_program_insns(ws, is, p, sh, l),
        cls.len() == 576,
        cls.subrange(0, 256) == l.cls@,
        cls.subrange(256, 320) == bt_vk(l),
        cls.subrange(320, 576) == l.fold@,
        0 <= at <= w.len(),
        w.len() <= isize::MAX,
        bt_block0(l, blk0, at),
        calls_ok(l, blk0),
        blk0[B_HI as int] <= w.len(),
        bt_run_from(is, sh, cls, w, at, blk0, s, blk, e, c0, mem, k),
        s == 0 || s == 1 || s == 3,
    ensures
        bt_searched(p, w, at, blk0, s, blk, l),
{
    let ll = l.lay();
    // BT-mark part 3: the run over the memory whose last mark is
    // `B_LAST`'s, which runs alike (`btsim::lemma_exec_b_mem`: no step
    // reads it).
    let mem0 = mem;
    let mem = if ll.mark {
        super::btnative::mlast(mem0, super::btnative::dec_mark(blk0[blast(ll)]))
    } else {
        mem0
    };
    super::btsim::lemma_exec_b_mem(is, c0, mem0, mem, k);
    assert(bt_run_from(is, sh, cls, w, at, blk0, s, blk, e, c0, mem, k));
    lemma_bt_program_insns(ws, is, p, sh, l);
    let q = nonutf(p);
    let fs = choose|fs: Seq<Facts>| cert_bt(ws, is, fs, sh);
    assert(bt_code(is, q, ll));
    // A plain program has no script run's check (VS-sr-c, BT-sr), and
    // neither has `q`, whose instructions are its.
    assert(plain(p) ==> crate::vm::spec::no_sr(q)) by {
        if plain(p) {
            assert forall|j: int| 0 <= j < q.insts@.len() implies !#[trigger] crate::vm::spec::sr_at(q, j) by {
                assert(!crate::vm::spec::sr_at(p, j));
            }
        }
    }
    assert(start_config(q, at) == start_config(p, at));
    lemma_block0_vars(l, blk0, at, q, is);
    // Layer 1 encodes no anchor that reads a newline of more than one
    // unit, and in UTF mode only the lookarounds `vm::bt::utf_looks`
    // admits, none without the bail class (`btutf::anchors_okl`,
    // `btutf::anchors_ok`), and the caseless backreferences it admits
    // (BT-ref-iU), none without the bail class either.
    // BT-lbu: a group lookaround in a program of the plain route
    // (`vm::bt::utf_looks`), whose bridge takes `btutfg::anchors_okg`, or
    // (BT-look-cond-u S1) off it, `btutf::anchors_okc`; BT-atomic-u: an
    // atomic group likewise (BT-atomic-u-cv: beside a condition or a
    // counted group), and none without the bail class
    // (`vm::bt::utf_unlooked`). BT-grp-ur: both beside recursion too
    // (`btutfg::anchors_okg`, `lemma_utf_okg_rec`).
    // BT-look-cond-u S2a: a lookahead assertion condition only in a
    // program with no recursion, off the plain route (it is no `plain`
    // one), `btutf::anchors_okc`.
    // BT-vlb-u (#2005): off it, a variable-length lookbehind too, in a
    // program with no verb and no recursion (`btutf::anchors_okw`).
    // BT-napl-u part c (#2365): with a non-atomic lookahead, or (N-lb-0,
    // N-lb-w, #2402) a non-atomic lookbehind of at most `LOOKN_MAX`
    // characters, in a program with no recursion whose only verbs are
    // unnamed COMMIT, PRUNE or SKIP (BT-look-verb-u, #2426;
    // `lemma_anchors_u`).
    assert(p.utf ==> (crate::vm::spec_nl::plain_nl(p) ==> super::btutfg::anchors_okg(p)) && (!crate::vm::spec_nl::plain_nl(p) ==> (!super::btutf_scs::has_nsl(p) ==> super::btutf::anchors_okw(p) && (crate::vm::spec_vlb::no_vlb(p) ==> anchors_okc(p)) && (!crate::vm::spec_vlb::no_vlb(p) ==> crate::vm::spec_vlb::no_verb_any(p) && crate::vm::spec::no_recurse(p))) && (super::btutf_scs::has_nsl(p) ==> crate::vm::spec_scs::verbs_cps_only(p) && crate::vm::spec::no_recurse(p))) && (!ll.bail ==> anchors_ok(p))) by {
        reveal(inst_ok);
        if p.utf {
            assert forall|j: int| 0 <= j < p.insts@.len() implies (#[trigger] p.insts@[j] matches Inst::Assert(a) ==> (reads_nl(a)
                ==> nl_unit(p.newline) < 256)) && (p.insts@[j] is LookStart ==> super::btutf::look1_utf_at(p, j) || crate::vm::spec::look_g_at(p, j) || crate::vm::spec::look_c_at(p, j) && crate::vm::spec::no_recurse(p) || crate::vm::spec_vlb::look_v_at(p, j) || crate::vm::spec_napl::look_n_at(p, j) || crate::vm::spec_scs::scs_at(p, j)) && (!ll.bail
                ==> !(p.insts@[j] is LookStart) && !(p.insts@[j] is AtomicStart) && !(p.insts@[j] is AtomicEnd)
                && super::btutf::no_refi(p.insts@[j])) && super::btutf::ref_ok_u(p, p.insts@[j]) by {
                assert(inst_ok(q, ll, j));
                assert(q.newline == p.newline);
                assert(crate::vm::bt::utf_looks(p));
            }
            if crate::vm::spec_nl::plain_nl(p) {
                // A plain program has no assertion condition.
                assert forall|j: int| 0 <= j < p.insts@.len() implies !#[trigger] crate::vm::spec::look_c_at(p, j) by {
                    assert(crate::vm::spec::no_look_c(p));
                }
                // BT-vlb-u: nor a variable-length lookbehind; BT-napl-u
                // part c, #2402: nor a non-atomic lookaround; BT-scs-u route: nor
                // a scan_substring.
                assert forall|j: int| 0 <= j < p.insts@.len() implies !#[trigger] crate::vm::spec_vlb::look_v_at(p, j)
                    && !crate::vm::spec_napl::look_n_at(p, j) && !crate::vm::spec_scs::scs_at(p, j) by {
                    assert(!crate::vm::spec_napl::na_inst(p.insts@[j]));
                }
            } else {
                lemma_anchors_u(p);
            }
        }
    }
    let d = exec_b(is, c0, mem, k)->0;
    let n = bt_fuel(c0);
    let kk = blk0[B_CALLS as int];
    let hi = blk0[B_HI as int];
    assert(n <= kk);
    assert(found_of(d.blk, ll) == bt_found(ll, blk)) by {
        assert(Seq::new(ll.nslots as nat, |j: int| dec_slot(blk[V0 + j])) =~= Seq::new(
            ll.nslots as nat,
            |j: int| word_slot(blk[V0 + j]),
        ));
    }
    // BT-scs: code that narrows the view is a program's with verbs
    // (`btscs::lemma_scs_not_plain`), whose answers the C side's premise
    // guards (`scs_call`): over another view no answer is asked.
    if ll.scs {
        super::btscs::lemma_scs_not_plain(is, p, ll);
    }
    assert forall|v: AttemptView<u8>|
        #[trigger] view_fits(v, w, blk0) && utf_view(p, v, at, ll.bail) && scs_call(l, blk0, v) && !super::btskipn::mk(p) implies {
        &&& crate::vm::spec_nl::plain_nl(p) ==> s == 1 ==> at <= blk[B_AT as int] <= hi && (forall|r: int| at <= r < blk[B_AT as int] ==> #[trigger] fails_c(p, v, r, kk))
            && finds_c(p, v, blk[B_AT as int], kk, bt_found(ll, blk))
        &&& crate::vm::spec_nl::plain_nl(p) ==> s == 3 ==> at <= blk[B_AT as int] <= hi && forall|r: int| at <= r < blk[B_AT as int] ==> #[trigger] fails_c(p, v, r, kk)
        &&& crate::vm::spec_nl::plain_nl(p) ==> s == 0 ==> forall|r: int| at <= r <= hi ==> #[trigger] fails_c(p, v, r, kk)
        &&& !crate::vm::spec_nl::plain_nl(p) ==> verb_searched(p, v, at, hi, kk, s, blk[B_AT as int], bt_found(ll, blk), vanswer(blk))
        &&& p.utf && crate::vm::spec_nl::plain_nl(p) && super::btutf::lazy_cut(p) ==> cut_searched(p, v, at, blk0, s, blk, l)
    } by {
        // BT-mark part 3: `q`'s instructions are `p`'s, with no
        // mark-setting verb.
        assert(!super::btskipn::mk(q)) by {
            assert forall|j: int| 0 <= j < q.insts@.len() implies #[trigger] crate::vm::spec::mark_name(q, j) is None by {
                assert(crate::vm::spec::mark_name(p, j) is None);
            }
            // BT-skipname-nomark (#2310): nor a `(*SKIP:NAME)`.
            assert forall|j: int| 0 <= j < q.insts@.len() implies #[trigger] crate::vm::spec::skip_named(q, j) is None by {
                assert(crate::vm::spec::skip_named(p, j) is None);
            }
        }
        assert(call_words(blk0, v));
        assert(bt_entry(c0, mem, ll, v, e, q));
        assert(ll.heads.len() == q.insts@.len());
        super::btnative::lemma_lead_le(q, 0);
        assert(p.insts@.len() < 0x1000);
        // BT-scs: the C side's premise (`scs_call`).
        if ll.scs {
            assert(sh.x12);
            assert(sh.slo == B_END);
            assert(blk0[B_NOTEOL as int] == 0);
            assert(!v.noteol);
        }
        super::btnative::lemma_bt_native(ws, is, fs, sh, q, ll, mem, v, e, c0, k);
        assert(searched(q, v, at, hi, n as int, s, blk[B_AT as int], found_of(d.blk, ll), ll.bail, ll.ctx, vans(ll, blk)));
        if !crate::vm::spec_nl::plain_nl(p) {
            // A program with verbs (BT-verbs), a condition (BT-cond), a
            // counted group's test or an empty-iteration check
            // (BT-count): outside UTF mode or, with the bail class, in it
            // (BT-u-cv), with a context map, its answers over `vm_run_cv`.
            assert(!crate::vm::spec_nl::plain_nl(q)) by {
                if crate::vm::spec_nl::plain_nl(q) {
                    crate::vm::spec_nl::lemma_plain_nl_insts(q, p);
                    assert forall|j: int| 0 <= j < p.insts@.len() implies #[trigger] crate::vm::spec::verb_kind(p, j) is None by {
                        assert(crate::vm::spec::verb_kind(q, j) is None);
                    }
                    assert(q.insts == p.insts);
                    // BT-sr, BT-X: `q`'s instructions are `p`'s.
                    assert forall|j: int| 0 <= j < p.insts@.len() implies !#[trigger] crate::vm::spec::sr_at(p, j) by {
                        assert(!crate::vm::spec::sr_at(q, j));
                    }
                    assert forall|j: int| 0 <= j < p.insts@.len() implies !#[trigger] crate::vm::spec::xg_at(p, j) by {
                        assert(!crate::vm::spec::xg_at(q, j));
                    }
                    // BT-callout-nop: nor a callout point.
                    assert forall|j: int| 0 <= j < p.insts@.len() implies !(#[trigger] p.insts@[j] is Callout) by {
                        assert(q.insts@[j] == p.insts@[j]);
                    }
                    // BT-accept-u: nor an `(*ACCEPT)`, which UTF mode
                    // takes too.
                    assert forall|j: int| 0 <= j < p.insts@.len() implies !#[trigger] crate::vm::spec::accept_at(p, j) by {
                        assert(q.insts@[j] == p.insts@[j]);
                        assert(!crate::vm::spec::accept_at(q, j));
                    }
                    // BT-look-cond-u S2a: nor an assertion condition, which
                    // in UTF mode is one outside it too.
                    assert forall|j: int| 0 <= j < p.insts@.len() implies !#[trigger] crate::vm::spec::look_c_at(p, j) by {
                        assert(q.insts@[j] == p.insts@[j]);
                        assert(!crate::vm::spec::look_c_at(q, j));
                    }
                }
            }
            assert(ll.verbs) by {
                reveal(super::btsim::lay_nc);
                crate::vm::spec_nl::lemma_nl_free(q);
                // BT-callout-nop: and has no callout point.
                crate::vm::spec_nl::lemma_co_free(q);
                // BT-sr, BT-X: a layout with no verbs is of a plain
                // program.
                if !ll.verbs {
                    super::btsim::lemma_code_no_verb(is, q, ll);
                }
            }
            if p.utf {
                // A UTF program with a condition, a counted group
                // (BT-u-cv) or recursion (BT-u-rec): with the bail class
                // (`vm::bt::utf_unlooked`), no `\R`, no script run or `\X`
                // (BT-X; a repeat, BT-X-rep-utf) beside recursion, callout
                // points in either (BT-callout-u, BT-callout-ur), and no
                // verb but
                // `btutf::verbs_ur`'s (BT-verbs-u; unnamed `(*ACCEPT)`s,
                // BT-accept-u S2; beside recursion, BT-verbs-ur)
                // (`vm::bt::utf_looks`, `btsim::inst_ok`):
                // its answers over `vm_run_cv` through the read-set bridge.
                assert(ll.bail);
                // With no recursion `btutf::cv_okl` (BT-atomic-u-cv), with
                // recursion `cv_okr`, groups (BT-grp-ur) and verbs
                // (BT-verbs-ur) included; with a variable-length lookbehind
                // `btutf::cv_okw` (BT-vlb-u, #2005).
                assert(cv_okr(p) || super::btutf::cv_okv(p) || super::btutf_scsb::cv_okn(p) && super::btutf_scs::has_nsl(
                    nonutf(p),
                )) by {
                    reveal(inst_ok);
                    // BT-verbs-u: a verb only of `btutf::verbs_u`, which has
                    // no recursion, or (BT-accept-u S2) only unnamed
                    // `(*ACCEPT)`s (`btutf::acc_only`), or (BT-verbs-ur)
                    // `btutf::verbs_rv`'s, beside recursion too.
                    assert forall|j: int| 0 <= j < p.insts@.len() implies (#[trigger] p.insts@[j] is Verb
                        ==> super::btutf::verbs_ur(p))
                        && (p.insts@[j] is ScriptRun ==> crate::vm::spec::no_recurse(p))
                        && (p.insts@[j] is ExtGrapheme ==> crate::vm::spec::no_recurse(p))
                        && !(p.insts@[j] is AnyNewline)
                        && (p.insts@[j] is NlWide && j > 0 && p.insts@[j - 1] is RepeatOne
                        ==> crate::vm::spec::no_recurse(p)) by {
                        assert(crate::vm::bt::utf_looks(p));
                        assert(inst_ok(q, ll, j));
                        assert(q.insts@[j] == p.insts@[j]);
                        // BT-R-rep-utf: a repeated `NlWide` only with no
                        // recursion (`btnlu2::nlrepw_ok`).
                        if j > 0 {
                            assert(inst_ok(q, ll, j - 1));
                            assert(q.insts@[j - 1] == p.insts@[j - 1]);
                            if p.insts@[j] is NlWide && p.insts@[j - 1] is RepeatOne {
                                assert(crate::vm::spec::no_recurse(q));
                                assert forall|i: int| 0 <= i < p.insts@.len() implies !crate::vm::spec::recurse_inst(
                                    #[trigger] p.insts@[i],
                                ) by {
                                    assert(q.insts@[i] == p.insts@[i]);
                                }
                            }
                        }
                    }
                    if !crate::vm::spec_napl::no_look_n(p) {
                        // BT-napl-u part c (#2365): a non-atomic lookahead,
                        // or lookbehind (#2402), in a `napl_prog` program (no variable-length
                        // lookbehind), `btutf_scsb::cv_okn` (#2380).
                        lemma_napl_u_vlb(is, p, ll);
                        assert forall|j: int| 0 <= j < p.insts@.len() implies (#[trigger] p.insts@[j] matches Inst::Assert(
                            a,
                        ) ==> (reads_nl(a) ==> nl_unit(p.newline) < 256)) by {
                            assert(inst_ok(q, ll, j));
                            assert(q.newline == p.newline);
                        }
                        super::btutf_napl::lemma_utf_okn(p);
                    } else if !crate::vm::spec_scs::no_scs(p) {
                        // BT-scs-u route (#2380): a scan_substring, in a
                        // `spec_scs::scs_prog` program (no variable-length
                        // lookbehind), `btutf_scsb::cv_okn`.
                        lemma_scs_u_vlb(is, p, ll);
                        assert forall|j: int| 0 <= j < p.insts@.len() implies (#[trigger] p.insts@[j] matches Inst::Assert(
                            a,
                        ) ==> (reads_nl(a) ==> nl_unit(p.newline) < 256)) by {
                            assert(inst_ok(q, ll, j));
                            assert(q.newline == p.newline);
                        }
                        super::btutf_napl::lemma_utf_oks(p);
                    } else if crate::vm::spec::no_recurse(p) {
                        assert(super::btutf::acc_only(p) ==> super::btutf::verbs_ua(p));
                        assert(super::btutf::verbs_rv(p) ==> super::btutf::verbs_ua(p));
                        if crate::vm::spec_vlb::no_vlb(p) {
                            assert(cv_okl(p));
                        } else {
                            assert(super::btutf::cv_okw(p));
                        }
                    } else {
                        // BT-grp-ur: groups beside recursion; BT-verbs-ur:
                        // and the verbs `spec::rv_verbs` admits.
                        lemma_utf_cvr(p, ll);
                    }
                }
                // BT-scs-u route (#2380): the attempts' view is the whole
                // subject's (`view_fits`).
                assert(super::btutf_scsb::view_pre(v)) by {
                    assert(v.whole.subrange(0, v.s.len() as int) =~= v.s);
                }
                lemma_verb_answers_u(p, v, at, hi, n as int, kk, s, blk[B_AT as int], bt_found(ll, blk), ll.ctx, vanswer(blk));
            } else {
                assert(q == p);
                // A program with recursion has only the verbs
                // `spec::rv_verbs` admits (BT-recurse, BT-recurse-v,
                // `btrecurse::recs_ok`): its run with the context map is
                // its run with verbs (`spec::lemma_run_cs_nv`), or
                // (BT-recurse-then, #2423) it is a program of
                // `spec_rt::rt_ok` (`spec_rt::lemma_run_cs_rt_start`).
                if !crate::vm::spec::no_recurse(p) {
                    super::btrecurse::lemma_rec_split(p, ll);
                    if super::btrecurse::rec_alone(p) {
                        super::btrecurse::lemma_rec_rv(p, ll);
                    }
                }
                lemma_verb_answers(
                    p,
                    v,
                    at,
                    hi,
                    n as int,
                    kk,
                    s,
                    blk[B_AT as int],
                    bt_found(ll, blk),
                    ll.ctx,
                    vanswer(blk),
                    ll.bail,
                );
            }
        } else {
            crate::vm::spec_nl::lemma_plain_nl_insts(p, q);
            // BT-callout-nop: nor a callout point, `q`'s instructions
            // being `p`'s.
            assert(crate::vm::spec_nl::co_free(q)) by {
                assert forall|j: int| 0 <= j < q.insts@.len() implies !(#[trigger] q.insts@[j] is Callout) by {
                    assert(q.insts@[j] == p.insts@[j]);
                }
            }
            crate::vm::spec_nl::lemma_co_free(q);
            // VS-nlw-rep: nor a repeated `NlWide` (`plain_nl` asks
            // `nlw_free`), `q`'s instructions being `p`'s.
            assert(crate::vm::nlrep::nlw_free(q)) by {
                assert forall|j: int| 0 < j < q.insts@.len() implies !(#[trigger] q.insts@[j] is NlWide && q.insts@[j - 1] is RepeatOne) by {
                    assert(q.insts@[j] == p.insts@[j]);
                    assert(q.insts@[j - 1] == p.insts@[j - 1]);
                }
            }
            lemma_no_verb_answers(p, v, at, hi, n as int, kk, s, blk0, blk, l);
        }
    }
    // BT-mark part 3: a program with a mark-setting verb.
    lemma_bt_native_mark(ws, is, p, sh, l, cls, w, at, blk0, s, blk, e, c0, mem, k);
}

/// [`lemma_bt_native_is`]'s arm of a program with a mark-setting verb
/// (BT-mark part 3): [`mark_searched`], from [`lemma_bt_native`]'s
/// `searched_m` for a search of one start, over the memory whose last
/// mark is `B_LAST`'s ([`lemma_mark_answers`]). Such a program is laid
/// out with the mark's words and verbs (`btnative::lemma_mark_verbs`);
/// the code's program is `nonutf(p)`, `p` itself outside UTF mode, with
/// recursion or not (BT-verbs-mur part 2, #2463).
#[verifier::spinoff_prover]
proof fn lemma_bt_native_mark(
    ws: Seq<u32>,
    is: Seq<Insn>,
    p: Program<u8>,
    sh: Shape,
    l: BtLayout,
    cls: Seq<u8>,
    w: Seq<u8>,
    at: int,
    blk0: Seq<int>,
    s: int,
    blk: Seq<int>,
    e: BtEnv,
    c0: Bm,
    mem: BMem,
    k: nat,
)
    requires
        bt_program_insns(ws, is, p, sh, l),
        cls.len() == 576,
        cls.subrange(0, 256) == l.cls@,
        cls.subrange(256, 320) == bt_vk(l),
        cls.subrange(320, 576) == l.fold@,
        0 <= at <= w.len(),
        w.len() <= isize::MAX,
        bt_block0(l, blk0, at),
        calls_ok(l, blk0),
        blk0[B_HI as int] <= w.len(),
        bt_run_from(is, sh, cls, w, at, blk0, s, blk, e, c0, mem, k),
        l.lay().mark ==> mem.last == super::btnative::dec_mark(blk0[blast(l.lay())]),
        s == 0 || s == 1 || s == 3,
    ensures
        mark_searched(p, w, at, blk0, s, blk, l),
{
    reveal(mark_searched);
    let ll = l.lay();
    if super::btskipn::mk(p) && blk0[B_HI as int] == at {
        lemma_bt_program_insns(ws, is, p, sh, l);
        let fs = choose|fs: Seq<Facts>| cert_bt(ws, is, fs, sh);
        // The code's program `q`: `p` outside UTF mode, and in it (BT-verbs-mu)
        // `p`'s instructions, laid out with the bail class
        // (`btsim::mark_lay` of `p`).
        let q = nonutf(p);
        assert(bt_code(is, q, ll));
        assert(q.insts == p.insts);
        assert(super::btskipn::mk(q)) by {
            if crate::vm::spec::no_mark(q) {
                assert forall|j: int| 0 <= j < p.insts@.len() implies #[trigger] crate::vm::spec::mark_name(p, j) is None by {
                    assert(crate::vm::spec::mark_name(q, j) is None);
                }
            }
            if crate::vm::spec::no_skip_name(q) {
                assert forall|j: int| 0 <= j < p.insts@.len() implies #[trigger] crate::vm::spec::skip_named(p, j) is None by {
                    assert(crate::vm::spec::skip_named(q, j) is None);
                }
            }
        }
        super::btnative::lemma_mark_verbs(is, q, ll);
        assert(super::btsim::mark_lay(p, ll));
        super::btutf_mark::lemma_mark_lay_u(p);
        // BT-mark-rec (#2328): beside recursion, only the verbs
        // `btrecurse::recs_ok` admits, a mark-setting one a
        // `(*MARK:NAME)`; of the code's program `q`, in UTF mode too
        // (BT-verbs-mur part 2, #2463).
        if !crate::vm::spec::no_recurse(p) {
            assert(!crate::vm::spec::no_recurse(q)) by {
                let j = choose|j: int| 0 <= j < p.insts@.len() && crate::vm::spec::recurse_inst(#[trigger] p.insts@[j]);
                assert(q.insts@[j] == p.insts@[j]);
            }
            super::btrecurse::lemma_rec_marks(q, ll);
            super::btskipn::lemma_skip_no_look(is, q, ll);
        }
        assert(start_config(q, at) == start_config(p, at));
        lemma_block0_vars(l, blk0, at, q, is);
        let d = exec_b(is, c0, mem, k)->0;
        let n = bt_fuel(c0);
        let kk = blk0[B_CALLS as int];
        assert(n <= kk);
        assert(found_of(d.blk, ll) == bt_found(ll, blk)) by {
            assert(Seq::new(ll.nslots as nat, |j: int| dec_slot(blk[V0 + j])) =~= Seq::new(
                ll.nslots as nat,
                |j: int| word_slot(blk[V0 + j]),
            ));
        }
        assert(super::btnative::marks_of(d.blk, ll) == bt_marks(ll, blk));
        assert(vans(ll, blk) == vanswer(blk));
        assert forall|v: AttemptView<u8>|
            #[trigger] view_fits(v, w, blk0) && utf_view(p, v, at, ll.bail) && crate::vm::spec_csm::ctx_marks(p, ll.ctx)
                && crate::vm::spec_csm::sk_csm(p, ll.ctx) implies {
            &&& s == 1 ==> ends_cm(p, v, at, kk, mem.last, (Ended::Match(bt_found(ll, blk)), bt_marks(ll, blk)))
            &&& s == 0 ==> ends_cm(
                p,
                v,
                at,
                kk,
                mem.last,
                (verb_ended(blk), crate::vm::spec::MarkPair { mark: 0, last: bt_marks(ll, blk).last }),
            )
        } by {
            assert(call_words(blk0, v));
            assert(bt_entry(c0, mem, ll, v, e, q));
            assert(ll.heads.len() == q.insts@.len());
            super::btnative::lemma_lead_le(q, 0);
            assert(p.insts@.len() < 0x1000);
            super::btnative::lemma_bt_native(ws, is, fs, sh, q, ll, mem, v, e, c0, k);
            if p.utf {
                // BT-verbs-mu: with the bail class (`btsim::mark_lay` of
                // `p`), over a view whose floor is at most `at`
                // (`utf_view`), the code's reads were below 0x80.
                assert(ll.bail);
                super::btutf_mark::lemma_mark_answers_u(
                    p,
                    v,
                    at,
                    n as int,
                    s,
                    bt_found(ll, blk),
                    bt_marks(ll, blk),
                    mem.last,
                    ll.ctx,
                    vanswer(blk),
                );
            } else {
                assert(q == p);
                lemma_mark_answers(p, v, at, n as int, kk, s, bt_found(ll, blk), bt_marks(ll, blk), mem.last, ll.ctx, vanswer(blk));
            }
        }
    }
}

/// [`lemma_bt_native_mark`] at one view: the run with static boundaries
/// and marks `btnative::searched_m` states is the run with marks
/// ([`lemma_run_csm_start_m`]), within the credit `kk`.
#[verifier::spinoff_prover]
proof fn lemma_mark_answers(
    p: Program<u8>,
    v: AttemptView<u8>,
    at: int,
    n: int,
    kk: int,
    s: int,
    fd: Found,
    mp: crate::vm::spec::MarkPair,
    l0: int,
    ctx: Seq<int>,
    vo: Option<Ended>,
)
    requires
        crate::vm::spec::ctx_ok(p, ctx),
        crate::vm::spec_csm::ctx_marks(p, ctx),
        // BT-mark-rec (#2328): or, beside recursion, the verbs
        // `btrecurse::lemma_rec_marks` gives.
        crate::vm::spec::no_recurse(p) || rec_verbs_m(p),
        crate::vm::spec_vlb::no_vlb(p),
        crate::vm::spec_csm::sk_csm(p, ctx),
        n <= kk,
        super::btnative::searched_m(p, v, at, n, s, fd, mp, l0, ctx, vo, false),
    ensures
        s == 1 ==> ends_cm(p, v, at, kk, l0, (Ended::Match(fd), mp)),
        s == 0 ==> ends_cm(
            p,
            v,
            at,
            kk,
            l0,
            (
                match vo {
                    Some(o) => o,
                    None => Ended::NoMatch,
                },
                crate::vm::spec::MarkPair { mark: 0, last: mp.last },
            ),
        ),
{
    let c = start_config(p, at);
    let e = Seq::<ChoiceC>::empty();
    if s == 1 {
        let m = choose|m: nat|
            m <= n && #[trigger] crate::vm::spec_csm::vm_run_csm(p, ctx, v, l0, c, e, m) == Some((Ended::Match(fd), mp));
        lemma_run_csm_start_m(p, ctx, v, l0, c, m);
        assert(crate::vm::spec::vm_run_cm(p, v, l0, c, e, m) == Some((Ended::Match(fd), mp)));
    }
    if s == 0 {
        let o = (
            match vo {
                Some(o) => o,
                None => Ended::NoMatch,
            },
            crate::vm::spec::MarkPair { mark: 0, last: mp.last },
        );
        let m = choose|m: nat| m <= n && #[trigger] crate::vm::spec_csm::vm_run_csm(p, ctx, v, l0, c, e, m) == Some(o);
        lemma_run_csm_start_m(p, ctx, v, l0, c, m);
        assert(crate::vm::spec::vm_run_cm(p, v, l0, c, e, m) == Some(o));
    }
}

/// The verbs of a program with recursion and a mark-setting verb
/// (BT-mark-rec, #2328, `btrecurse::lemma_rec_marks`): each unnamed one
/// is one `spec::rv_verb` admits, each that sets a mark is a
/// `(*MARK:NAME)`, and a `(*SKIP:NAME)` only with no lookaround (#2329,
/// `btskipn::lemma_skip_no_look`).
pub(crate) open spec fn rec_verbs_m(p: Program<u8>) -> bool {
    &&& crate::vm::spec::rv_verbs(p)
    &&& (crate::vm::spec::no_skip_name(p) || crate::vm::spec::no_look(p))
    &&& forall|k: int|
        0 <= k < p.insts@.len() && #[trigger] crate::vm::spec::mark_name(p, k) is Some
            ==> crate::vm::spec::mark_only(p, k) is Some
}

/// [`lemma_mark_answers`]'s run from the attempt's start, where it
/// answers: with no recursion `spec_csm::lemma_run_csm_start`, beside
/// recursion (BT-mark-rec, #2328) `spec_csm_rv::lemma_run_csm_rv`, whose
/// premises are [`rec_verbs_m`]'s.
pub(crate) proof fn lemma_run_csm_start_m(p: Program<u8>, ctx: Seq<int>, v: AttemptView<u8>, l0: int, c: crate::vm::spec::Config, m: nat)
    requires
        crate::vm::spec::ctx_ok(p, ctx),
        crate::vm::spec_csm::ctx_marks(p, ctx),
        crate::vm::spec::no_recurse(p) || rec_verbs_m(p),
        crate::vm::spec_vlb::no_vlb(p),
        crate::vm::spec_csm::sk_csm(p, ctx),
        c.pc == 0,
        crate::vm::spec_csm::vm_run_csm(p, ctx, v, l0, c, Seq::<ChoiceC>::empty(), m) is Some,
    ensures
        crate::vm::spec_csm::vm_run_csm(p, ctx, v, l0, c, Seq::<ChoiceC>::empty(), m) == crate::vm::spec::vm_run_cm(
            p,
            v,
            l0,
            c,
            Seq::<ChoiceC>::empty(),
            m,
        ),
{
    if crate::vm::spec::no_recurse(p) {
        crate::vm::spec_csm::lemma_run_csm_start(p, ctx, v, l0, c, m);
    } else {
        crate::vm::spec_csm_rv::lemma_run_csm_rv(p, ctx, v, l0, c, Seq::<ChoiceC>::empty(), m);
    }
}

/// [`lemma_bt_native_is`] at one view, for a program with no verb: the
/// state model's answers over `vm_run_c` (`lemma_within_c`).
#[verifier::spinoff_prover]
proof fn lemma_no_verb_answers(
    p: Program<u8>,
    v: AttemptView<u8>,
    at: int,
    hi: int,
    n: int,
    kk: int,
    s: int,
    blk0: Seq<int>,
    blk: Seq<int>,
    l: BtLayout,
)
    requires
        plain(p),
        crate::vm::spec::no_sr(nonutf(p)),
        crate::vm::spec::no_nl(nonutf(p)),
        crate::vm::nlrep::nlw_free(nonutf(p)),
        crate::vm::spec::no_co(nonutf(p)),
        p.utf ==> super::btutfg::anchors_okg(p),
        p.utf && !l.lay().bail ==> anchors_ok(p),
        p.insts@.len() < 0x1000,
        utf_view(p, v, at, l.lay().bail),
        0 <= v.floor,
        0 <= at <= v.s.len(),
        hi <= v.s.len(),
        n <= kk,
        hi == blk0[B_HI as int],
        kk == blk0[B_CALLS as int],
        blk0.len() > B_HI && blk0.len() > B_CALLS && blk.len() > B_AT,
        s == 0 || s == 1 || s == 3,
        searched(nonutf(p), v, at, hi, n, s, blk[B_AT as int], bt_found(l.lay(), blk), l.lay().bail, l.lay().ctx, vans(l.lay(), blk)),
    ensures
        s == 1 ==> at <= blk[B_AT as int] <= hi && (forall|r: int| at <= r < blk[B_AT as int] ==> #[trigger] fails_c(p, v, r, kk))
            && finds_c(p, v, blk[B_AT as int], kk, bt_found(l.lay(), blk)),
        s == 3 ==> at <= blk[B_AT as int] <= hi && forall|r: int| at <= r < blk[B_AT as int] ==> #[trigger] fails_c(p, v, r, kk),
        s == 0 ==> forall|r: int| at <= r <= hi ==> #[trigger] fails_c(p, v, r, kk),
        p.utf && super::btutf::lazy_cut(p) ==> cut_searched(p, v, at, blk0, s, blk, l),
{
    let ll = l.lay();
    let q = nonutf(p);
    assert(plain(q)) by {
        assert forall|k: int| 0 <= k < q.insts@.len() implies #[trigger] crate::vm::spec::verb_kind(q, k) is None by {
            assert(crate::vm::spec::verb_kind(p, k) is None);
        }
        assert forall|k: int| 0 <= k < q.insts@.len() implies !#[trigger] crate::vm::spec::accept_at(q, k) by {
            assert(!crate::vm::spec::accept_at(p, k));
        }
        // BT-sr, BT-X.
        assert forall|k: int| 0 <= k < q.insts@.len() implies !#[trigger] crate::vm::spec::xg_at(q, k) by {
            assert(!crate::vm::spec::xg_at(p, k));
        }
        assert(q.insts == p.insts);
    }
    if p.utf && super::btutf::lazy_cut(p) {
        lemma_cut_answers(p, v, at, n, s, blk0, blk, l);
    }
    if s == 0 {
        lemma_no_vans(q, v, at, hi, n, blk[B_AT as int], bt_found(ll, blk), ll.bail, ll.ctx, vans(ll, blk));
    }
    if s == 1 {
        let x = blk[B_AT as int];
        assert forall|r: int| at <= r < x implies #[trigger] fails_c(p, v, r, kk) by {
            assert(fails_within(q, v, r, n, ll.bail, ll.ctx));
            lemma_within_c(p, v, r, n, ll.bail, ll.ctx, None);
            lemma_attempt_c(p, v, at, r, n, kk, None, ll.bail);
        }
        assert(finds_within(q, v, x, n, bt_found(ll, blk), ll.bail, ll.ctx));
        lemma_within_c(p, v, x, n, ll.bail, ll.ctx, Some(bt_found(ll, blk)));
        lemma_attempt_c(p, v, at, x, n, kk, Some(bt_found(ll, blk)), ll.bail);
    } else if s == 3 {
        let x = blk[B_AT as int];
        assert forall|r: int| at <= r < x implies #[trigger] fails_c(p, v, r, kk) by {
            assert(fails_within(q, v, r, n, ll.bail, ll.ctx));
            lemma_within_c(p, v, r, n, ll.bail, ll.ctx, None);
            lemma_attempt_c(p, v, at, r, n, kk, None, ll.bail);
        }
    } else {
        assert forall|r: int| at <= r <= hi implies #[trigger] fails_c(p, v, r, kk) by {
            assert(fails_within(q, v, r, n, ll.bail, ll.ctx));
            lemma_within_c(p, v, r, n, ll.bail, ll.ctx, None);
            lemma_attempt_c(p, v, at, r, n, kk, None, ll.bail);
        }
    }
}

/// With no verb no attempt ends with a verb's outcome
/// (`spec::lemma_run_cs_c`), so a status-0 search is every attempt
/// failing.
proof fn lemma_no_vans(
    q: Program<u8>,
    v: AttemptView<u8>,
    at: int,
    hi: int,
    n: int,
    x: int,
    fd: Found,
    rd: bool,
    ctx: Seq<int>,
    vo: Option<Ended>,
)
    requires
        plain(q),
        crate::vm::spec::no_sr(q),
        crate::vm::spec::no_nl(q),
        crate::vm::nlrep::nlw_free(q),
        crate::vm::spec::no_co(q),
        searched(q, v, at, hi, n, 0, x, fd, rd, ctx, vo),
        vo is None || vo->0 is Commit || vo->0 is Prune || vo->0 is Skip,
    ensures
        forall|r: int| at <= r <= hi ==> #[trigger] fails_within(q, v, r, n, rd, ctx),
{
    if vo is Some {
        let y = choose|y: int|
            at <= y <= hi && (forall|r: int| at <= r < y ==> #[trigger] fails_within(q, v, r, n, rd, ctx)) && #[trigger] ends_within(
                q,
                v,
                y,
                n,
                rd,
                ctx,
                vo->0,
            );
        let m = choose|m: nat| m <= n && #[trigger] vm_run_cs(q, ctx, v, start_config(q, y), Seq::<ChoiceC>::empty(), m) == Some(vo->0);
        lemma_run_cs_c(q, ctx, v, start_config(q, y), Seq::<ChoiceC>::empty(), m);
        assert(false);
    }
}

/// An attempt of a program with a context map and no recursion's
/// instruction (`no_recurse`), or with only the verbs `spec::rv_verbs`
/// admits (BT-recurse, BT-recurse-v), ending with
/// `o` in the run with the static boundary (`vm_run_cs`) ends so in
/// `vm_run_cv` (`spec::lemma_run_cs_start`, `spec::lemma_run_cs_nv`); or
/// (BT-recurse-then, #2423) of a program of `spec_rt::rt_ok`
/// (`spec_rt::lemma_run_cs_rt_start`).
proof fn lemma_end_cv(p: Program<u8>, v: AttemptView<u8>, r: int, n: int, kk: int, ctx: Seq<int>, o: Ended)
    requires
        crate::vm::spec::ctx_ok(p, ctx),
        crate::vm::spec::no_recurse(p) || crate::vm::spec::rv_verbs(p) || crate::vm::spec_rt::rt_ok(p, ctx),
        n <= kk,
        exists|m: nat| m <= n && #[trigger] vm_run_cs(p, ctx, v, start_config(p, r), Seq::<ChoiceC>::empty(), m) == Some(o),
    ensures
        ends_cv(p, v, r, kk, o),
{
    let m = choose|m: nat| m <= n && #[trigger] vm_run_cs(p, ctx, v, start_config(p, r), Seq::<ChoiceC>::empty(), m) == Some(o);
    if crate::vm::spec::no_recurse(p) {
        lemma_run_cs_start(p, ctx, v, start_config(p, r), m);
    } else if crate::vm::spec_rt::rt_ok(p, ctx) {
        crate::vm::spec_rt::lemma_run_cs_rt_start(p, ctx, v, start_config(p, r), m);
    } else {
        crate::vm::spec::lemma_run_cs_nv(p, ctx, v, start_config(p, r), Seq::<ChoiceC>::empty(), m);
    }
}

/// [`lemma_bt_native_is`] at one view, for a program with verbs
/// (BT-verbs): [`verb_searched`] from the search's answers over
/// `vm_run_cs`.
#[verifier::spinoff_prover]
proof fn lemma_verb_answers(
    p: Program<u8>,
    v: AttemptView<u8>,
    at: int,
    hi: int,
    n: int,
    kk: int,
    s: int,
    x: int,
    fd: Found,
    ctx: Seq<int>,
    vo: Option<Ended>,
    rd: bool,
)
    requires
        crate::vm::spec::ctx_ok(p, ctx),
        crate::vm::spec::no_recurse(p) || crate::vm::spec::rv_verbs(p) || crate::vm::spec_rt::rt_ok(p, ctx),
        n <= kk,
        searched(p, v, at, hi, n, s, x, fd, rd, ctx, vo),
    ensures
        verb_searched(p, v, at, hi, kk, s, x, fd, vo),
{
    if s == 1 {
        assert forall|r: int| at <= r < x implies #[trigger] ends_cv(p, v, r, kk, Ended::NoMatch) by {
            assert(fails_within(p, v, r, n, rd, ctx));
            lemma_end_cv(p, v, r, n, kk, ctx, Ended::NoMatch);
        }
        assert(finds_within(p, v, x, n, fd, rd, ctx));
        lemma_end_cv(p, v, x, n, kk, ctx, Ended::Match(fd));
    }
    if s == 3 {
        assert forall|r: int| at <= r < x implies #[trigger] ends_cv(p, v, r, kk, Ended::NoMatch) by {
            assert(fails_within(p, v, r, n, rd, ctx));
            lemma_end_cv(p, v, r, n, kk, ctx, Ended::NoMatch);
        }
    }
    if s == 0 && vo is None {
        assert forall|r: int| at <= r <= hi implies #[trigger] ends_cv(p, v, r, kk, Ended::NoMatch) by {
            assert(fails_within(p, v, r, n, rd, ctx));
            lemma_end_cv(p, v, r, n, kk, ctx, Ended::NoMatch);
        }
    }
    if s == 0 && vo is Some {
        let y = choose|y: int|
            at <= y <= hi && (forall|r: int| at <= r < y ==> #[trigger] fails_within(p, v, r, n, rd, ctx)) && #[trigger] ends_within(
                p,
                v,
                y,
                n,
                rd,
                ctx,
                vo->0,
            );
        lemma_end_cv(p, v, y, n, kk, ctx, vo->0);
        assert forall|r: int| at <= r < y implies #[trigger] ends_cv(p, v, r, kk, Ended::NoMatch) by {
            assert(fails_within(p, v, r, n, rd, ctx));
            lemma_end_cv(p, v, r, n, kk, ctx, Ended::NoMatch);
        }
    }
}

/// BT-napl-u part c (#2365): a UTF program with a non-atomic lookahead
/// (or, #2402, a non-atomic lookbehind of at most `LOOKN_MAX` characters) is
/// laid out with BT-napl's flag (its `LookStart` is no group's,
/// `btsim::inst_ok`) and without BT-scs's (`spec_scs::scs_prog` has no
/// non-atomic lookaround), so `nonutf(p)` is `spec_napl::napl_prog`'s:
/// `p` has no variable-length lookbehind.
proof fn lemma_napl_u_vlb(is: Seq<Insn>, p: Program<u8>, ll: BtLay)
    requires
        p.utf,
        super::btsim::bt_code(is, nonutf(p), ll),
        !crate::vm::spec_napl::no_look_n(p),
    ensures
        crate::vm::spec_vlb::no_vlb(p),
{
    let q = nonutf(p);
    let k = choose|k: int| 0 <= k < p.insts@.len() && #[trigger] crate::vm::spec_napl::look_n_at(p, k);
    crate::vm::spec_napl::lemma_look_n_apart(p, k);
    assert(q.insts == p.insts);
    // A non-atomic lookaround in UTF mode is one outside it: a lookbehind
    // of at most `LOOKN_MAX` characters is one of any length there
    // (N-lb-w, #2402, `spec_lbu::behind_ok`).
    reveal(crate::vm::spec_lbu::behind_ok);
    assert(crate::vm::spec_napl::look_n_at(q, k));
    crate::vm::spec_napl::lemma_look_n_apart(q, k);
    assert(inst_ok(q, ll, k));
    if !ll.napl {
        reveal(inst_ok);
        assert(nonutf(q).insts == q.insts);
        assert(!super::btvlb::vlb_at(q, k));
        assert(!super::btscs::own_s(q, ll, k));
        assert(super::btsim::group_ok(q, ll, k));
        assert(false);
    }
    if ll.scs {
        reveal(super::btscs::scs_adm);
        assert(crate::vm::spec_scs::scs_prog(q));
        reveal(crate::vm::spec_scs::scs_prog);
        assert(crate::vm::spec_napl::no_napl(q));
        assert(false);
    }
    assert(crate::vm::spec_napl::napl_prog(q));
    reveal(crate::vm::spec_napl::napl_prog);
    assert(crate::vm::spec_vlb::no_vlb(q));
    assert forall|j: int| 0 <= j < p.insts@.len() implies !#[trigger] crate::vm::spec_vlb::look_v_at(p, j) by {
        assert(!crate::vm::spec_vlb::look_v_at(q, j));
    }
}

/// BT-scs-u route (#2380): a UTF program with a scan_substring is laid
/// out with BT-scs's flag (its `LookStart` is no group's,
/// `btsim::inst_ok`), so `nonutf(p)` is `spec_scs::scs_prog`'s
/// (`btscs::scs_adm`): `p` has no variable-length lookbehind.
proof fn lemma_scs_u_vlb(is: Seq<Insn>, p: Program<u8>, ll: BtLay)
    requires
        p.utf,
        super::btsim::bt_code(is, nonutf(p), ll),
        !crate::vm::spec_scs::no_scs(p),
    ensures
        crate::vm::spec_vlb::no_vlb(p),
{
    let q = nonutf(p);
    let k = choose|k: int| 0 <= k < p.insts@.len() && #[trigger] crate::vm::spec_scs::scs_at(p, k);
    assert(q.insts == p.insts);
    assert(crate::vm::spec_scs::scs_at(q, k));
    crate::vm::spec_scs::lemma_scs_apart(q, k);
    assert(inst_ok(q, ll, k));
    if !ll.scs {
        reveal(inst_ok);
        assert(nonutf(q).insts == q.insts);
        assert(!super::btvlb::vlb_at(q, k));
        assert(!super::btscs::own_s(q, ll, k));
        assert(super::btsim::group_ok(q, ll, k));
        assert(false);
    }
    reveal(super::btscs::scs_adm);
    crate::vm::spec_scs::lemma_scs_prog(q);
    assert forall|j: int| 0 <= j < p.insts@.len() implies !#[trigger] crate::vm::spec_vlb::look_v_at(p, j) by {
        assert(!crate::vm::spec_vlb::look_v_at(q, j));
    }
}

/// The anchors' facts of a UTF program of `lemma_bt_native_is` off the
/// plain route, from its instructions' (BT-vlb-u, #2005; BT-napl-u part c,
/// #2365; lookbehinds too, #2402): with no non-atomic lookaround
/// `btutf::anchors_okw` (and so on),
/// with one no recursion and no verb but an unnamed `(*COMMIT)`,
/// `(*PRUNE)` or `(*SKIP)` at which `spec::rv_free` holds
/// (`spec_scs::verbs_cps_only`, BT-look-verb-u, #2426; `vm::bt::utf_looks`).
proof fn lemma_anchors_u(p: Program<u8>)
    requires
        p.utf,
        crate::vm::bt::utf_looks(p),
        forall|j: int|
            0 <= j < p.insts@.len() ==> (#[trigger] p.insts@[j] matches Inst::Assert(a) ==> (reads_nl(a) ==> nl_unit(
                p.newline,
            ) < 256)) && (p.insts@[j] is LookStart ==> super::btutf::look1_utf_at(p, j) || crate::vm::spec::look_g_at(p, j)
                || crate::vm::spec::look_c_at(p, j) && crate::vm::spec::no_recurse(p) || crate::vm::spec_vlb::look_v_at(p, j)
                || crate::vm::spec_napl::look_n_at(p, j) || crate::vm::spec_scs::scs_at(p, j)),
    ensures
        !super::btutf_scs::has_nsl(p) ==> super::btutf::anchors_okw(p) && (crate::vm::spec_vlb::no_vlb(p) ==> anchors_okc(
            p,
        )) && (!crate::vm::spec_vlb::no_vlb(p) ==> crate::vm::spec_vlb::no_verb_any(p) && crate::vm::spec::no_recurse(p)),
        super::btutf_scs::has_nsl(p) ==> crate::vm::spec_scs::verbs_cps_only(p) && crate::vm::spec::no_recurse(p),
{
    if !super::btutf_scs::has_nsl(p) {
        assert(super::btutf::anchors_okw(p)) by {
            assert forall|j: int| 0 <= j < p.insts@.len() implies !#[trigger] crate::vm::spec_napl::look_n_at(p, j)
                && !crate::vm::spec_scs::scs_at(p, j) by {}
        }
        super::btutf::lemma_utf_okw(p);
    } else if !crate::vm::spec_napl::no_look_n(p) {
        let k = choose|k: int| 0 <= k < p.insts@.len() && #[trigger] crate::vm::spec_napl::look_n_at(p, k);
        crate::vm::spec_napl::lemma_look_n_apart(p, k);
        assert(!crate::vm::spec_vlb::look_v_at(p, k));
        assert(p.insts@[k] is LookStart);
    } else {
        // BT-scs-u route (#2380): a scan_substring, likewise.
        let k = choose|k: int| 0 <= k < p.insts@.len() && #[trigger] crate::vm::spec_scs::scs_at(p, k);
        crate::vm::spec_scs::lemma_scs_apart(p, k);
        assert(!crate::vm::spec_vlb::look_v_at(p, k));
        assert(p.insts@[k] is LookStart);
    }
}

/// One attempt of a UTF program with a condition, a counted group
/// (BT-u-cv) or recursion (BT-u-rec) at `r`: the code's run of
/// `nonutf(p)` over the static boundaries (`vm_run_cs`) that ended with
/// `o` within `n` steps, its reads below 0x80 or, for no match, at a start
/// the skip of an ASCII-led program steps over, is the run with verbs of
/// `p` itself (`spec::lemma_run_cs_start`, `btutf::lemma_run_view_cv`;
/// with recursion `spec::lemma_run_cs_nv`, `btutf_rec::lemma_run_view_cvr`;
/// `btskip::lemma_led_rejects_cv`), within `kk`.
proof fn lemma_attempt_cv(p: Program<u8>, v: AttemptView<u8>, r: int, n: int, kk: int, ctx: Seq<int>, o: Ended)
    requires
        p.utf,
        cv_okr(p) || super::btutf::cv_okv(p) || super::btutf_scsb::cv_okn(p) && super::btutf_scs::has_nsl(nonutf(p)),
        super::btutf_scsb::view_pre(v),
        crate::vm::spec::ctx_ok(nonutf(p), ctx),
        p.insts@.len() < 0x1000,
        0 <= v.floor <= r <= v.s.len(),
        n <= kk,
        exists|m: nat|
            m <= n && #[trigger] vm_run_cs(nonutf(p), ctx, v, start_config(nonutf(p), r), Seq::<ChoiceC>::empty(), m) == Some(
                o,
            ) && (reads_ascii(nonutf(p), v, start_config(nonutf(p), r), Seq::<ChoiceC>::empty(), m) || (o is NoMatch
                && led_b(nonutf(p), v, r))),
    ensures
        ends_cv(p, v, r, kk, o),
{
    let q = nonutf(p);
    let st = Seq::<ChoiceC>::empty();
    let c0 = start_config(q, r);
    let m = choose|m: nat|
        m <= n && #[trigger] vm_run_cs(q, ctx, v, c0, st, m) == Some(o) && (reads_ascii(q, v, c0, st, m) || (o is NoMatch
            && led_b(q, v, r)));
    assert(start_config(p, r) == c0);
    // BT-napl-u part c (#2365): a program with a non-atomic lookaround
    // (`btutf_scsb::cv_okn`, #2380; lookbehinds too, #2402) has only the
    // verbs `spec::rv_verbs` admits (BT-look-verb-u, #2426), so its run
    // over the static boundaries is its run with verbs, whose bridge over
    // the empty stack is `btutf_scsb::nsl_ok`'s.
    if !(cv_okr(p) || super::btutf::cv_okv(p)) {
        super::btutf_verbn::lemma_okn_rv(p);
        crate::vm::spec_scs::lemma_no_rs(st);
        crate::vm::spec::lemma_run_cs_nv(q, ctx, v, c0, st, m);
        if reads_ascii(q, v, c0, st, m) {
            assert(super::btutf::frames_ok(q, v.s, st));
            assert(super::btutf_scsb::places_gm(p, c0, st, v.floor));
            if crate::vm::spec_scs::no_scs(p) {
                assert(super::btutf_scsb::nsl_ok(p, v, c0, st));
            } else {
                // BT-scs-u route (#2380): with a scan_substring, the
                // bridge over the view in force, from the whole view and
                // the empty stack (`btutf_scsc::scs_ok`).
                assert(super::btutf_scsb::frames_okv(q, v, st));
                assert(super::btutf_scsc::scs_inv(q, v, st));
                assert(super::btutf_scsc::scs_ok(p, v, c0, st));
            }
            lemma_run_view_cv(p, v, c0, st, m);
        } else {
            assert(c0.pc == 0);
            lemma_led_rejects_cv(p, v, v, c0, m);
        }
        assert(vm_run_cv(p, v, start_config(p, r), st, m) == Some(o));
        return;
    }
    // A program of `cv_okl` (BT-atomic-u-cv) or of `cv_okr`, whose atomic
    // groups and lookaround groups BT-grp-ur admits.
    if super::btutf::cv_okv(p) {
        lemma_cv_okl_norec(p);
    } else {
        lemma_cvr_nonutf(p);
    }
    if crate::vm::spec::no_recurse(p) {
        if !super::btutf::cv_okv(p) {
            lemma_cvr_okl(p);
        }
        if cv_okl(p) {
            lemma_cv_okl_nonutf(p);
        }
        lemma_cv_okl_norec(p);
        crate::vm::spec::lemma_run_cs_start(q, ctx, v, c0, m);
    } else {
        // With recursion (BT-u-rec): only the verbs `spec::rv_verbs`
        // admits (BT-verbs-ur, `cv_okr` of `q`), so its run over the
        // static boundaries is its run with verbs.
        crate::vm::spec::lemma_run_cs_nv(q, ctx, v, c0, st, m);
    }
    if reads_ascii(q, v, c0, st, m) {
        assert(super::btutf::frames_ok(q, v.s, st));
        assert(super::btutf::places_ge(p, c0, st, v.floor));
        // BT-grp-ur: both bridges start over the empty stack, which holds
        // no closed marker.
        crate::vm::spec_napl::lemma_no_closed(st);
        if crate::vm::spec::no_recurse(p) {
            // BT-verbs-u S2a: the bridge carries the contexts from the
            // attempt's start.
            assert(c0.pc == 0);
            super::btutf_ctx::lemma_ca_start(q);
            lemma_run_view_cv(p, v, c0, st, m);
        } else {
            lemma_run_view_cvr(p, v, c0, st, m);
        }
    } else {
        assert(c0.pc == 0);
        lemma_led_rejects_cv(p, v, v, c0, m);
    }
    assert(vm_run_cv(p, v, start_config(p, r), st, m) == Some(o));
}

/// [`lemma_verb_answers`] for a UTF program with a condition, a counted
/// group (BT-u-cv) or recursion (BT-u-rec): [`verb_searched`] of `p` from
/// the search's answers over the code's program `nonutf(p)` with the bail
/// class, an attempt at a time ([`lemma_attempt_cv`]). With the verbs of
/// `btutf::verbs_u` (BT-verbs-u, #1968), and since BT-verbs-ur (#2171)
/// beside recursion those `spec::rv_verbs` admits, a status 0 can carry
/// a verb's outcome, and the `s == 0 && vo is Some` branch answers it
/// through [`lemma_attempt_cv`], with recursion or not.
#[verifier::spinoff_prover]
proof fn lemma_verb_answers_u(
    p: Program<u8>,
    v: AttemptView<u8>,
    at: int,
    hi: int,
    n: int,
    kk: int,
    s: int,
    x: int,
    fd: Found,
    ctx: Seq<int>,
    vo: Option<Ended>,
)
    requires
        p.utf,
        cv_okr(p) || super::btutf::cv_okv(p) || super::btutf_scsb::cv_okn(p) && super::btutf_scs::has_nsl(nonutf(p)),
        super::btutf_scsb::view_pre(v),
        crate::vm::spec::ctx_ok(nonutf(p), ctx),
        p.insts@.len() < 0x1000,
        0 <= v.floor <= at,
        hi <= v.s.len(),
        n <= kk,
        vo is None || vo->0 is Commit || vo->0 is Prune || vo->0 is Skip,
        searched(nonutf(p), v, at, hi, n, s, x, fd, true, ctx, vo),
    ensures
        verb_searched(p, v, at, hi, kk, s, x, fd, vo),
{
    let q = nonutf(p);
    if s == 1 {
        assert forall|r: int| at <= r < x implies #[trigger] ends_cv(p, v, r, kk, Ended::NoMatch) by {
            assert(fails_within(q, v, r, n, true, ctx));
            lemma_attempt_cv(p, v, r, n, kk, ctx, Ended::NoMatch);
        }
        assert(finds_within(q, v, x, n, fd, true, ctx));
        lemma_attempt_cv(p, v, x, n, kk, ctx, Ended::Match(fd));
    }
    if s == 3 {
        assert forall|r: int| at <= r < x implies #[trigger] ends_cv(p, v, r, kk, Ended::NoMatch) by {
            assert(fails_within(q, v, r, n, true, ctx));
            lemma_attempt_cv(p, v, r, n, kk, ctx, Ended::NoMatch);
        }
    }
    if s == 0 && vo is None {
        assert forall|r: int| at <= r <= hi implies #[trigger] ends_cv(p, v, r, kk, Ended::NoMatch) by {
            assert(fails_within(q, v, r, n, true, ctx));
            lemma_attempt_cv(p, v, r, n, kk, ctx, Ended::NoMatch);
        }
    }
    if s == 0 && vo is Some {
        let y = choose|y: int|
            at <= y <= hi && (forall|r: int| at <= r < y ==> #[trigger] fails_within(q, v, r, n, true, ctx)) && #[trigger] ends_within(
                q,
                v,
                y,
                n,
                true,
                ctx,
                vo->0,
            );
        let m = choose|m: nat|
            m <= n && #[trigger] vm_run_cs(q, ctx, v, start_config(q, y), Seq::<ChoiceC>::empty(), m) == Some(vo->0) && reads_ascii(
                q,
                v,
                start_config(q, y),
                Seq::<ChoiceC>::empty(),
                m,
            );
        // BT-verbs-u: an attempt that ended with a verb's outcome, its
        // reads below 0x80, ends so in `p` itself; with recursion too
        // (BT-verbs-ur).
        lemma_attempt_cv(p, v, y, n, kk, ctx, vo->0);
        assert forall|r: int| at <= r < y implies #[trigger] ends_cv(p, v, r, kk, Ended::NoMatch) by {
            assert(fails_within(q, v, r, n, true, ctx));
            lemma_attempt_cv(p, v, r, n, kk, ctx, Ended::NoMatch);
        }
    }
}

/// The block `blk` a call left is `blk0` but for the words stores may
/// write (`sh.slo..sh.shi`): the result and the variables.
pub open spec fn bt_kept(sh: Shape, blk0: Seq<int>, blk: Seq<int>) -> bool {
    &&& blk.len() == blk0.len()
    &&& forall|j: int| 0 <= j < blk0.len() && !(sh.slo <= j < sh.shi) ==> #[trigger] blk[j] == blk0[j]
}

/// A call of certified code ([`bt_program_code`]) that the hardware ran as
/// S-jit-2's model runs it ([`bt_ran`]) keeps every block word outside the
/// store range ([`bt_kept`], JS1's `btrun::lemma_bt_stores`): the data
/// words and the call's words, so a caller may keep them for its next
/// call.
pub proof fn lemma_bt_kept(
    ws: Seq<u32>,
    p: Program<u8>,
    sh: Shape,
    l: BtLayout,
    cls: Seq<u8>,
    w: Seq<u8>,
    at: int,
    blk0: Seq<int>,
    s: int,
    blk: Seq<int>,
)
    requires
        bt_program_code(ws, p, sh, l),
        bt_ran(ws, sh, cls, w, at, blk0, s, blk),
    ensures
        bt_kept(sh, blk0, blk),
{
    lemma_bt_program_code(ws, p, sh, l);
    let (is, fs) = choose|is: Seq<Insn>, fs: Seq<Facts>| cert_bt(ws, is, fs, sh) && bt_code(is, nonutf(p), l.lay());
    assert(words_bt(ws, is));
    let (e, c0, mem, k) = choose|e: BtEnv, c0: Bm, mem: BMem, k: nat|
        bt_run_from(is, sh, cls, w, at, blk0, s, blk, e, c0, mem, k);
    super::btrun::lemma_bt_stores(ws, is, fs, sh, e, c0, mem, k);
}

/// [`lemma_bt_kept`] for one run of the named instructions the words are
/// ([`bt_program_insns`]).
pub(crate) proof fn lemma_bt_kept_is(
    ws: Seq<u32>,
    is: Seq<Insn>,
    p: Program<u8>,
    sh: Shape,
    l: BtLayout,
    cls: Seq<u8>,
    w: Seq<u8>,
    at: int,
    blk0: Seq<int>,
    s: int,
    blk: Seq<int>,
    e: BtEnv,
    c0: Bm,
    mem: BMem,
    k: nat,
)
    requires
        bt_program_insns(ws, is, p, sh, l),
        bt_run_from(is, sh, cls, w, at, blk0, s, blk, e, c0, mem, k),
    ensures
        bt_kept(sh, blk0, blk),
{
    lemma_bt_program_insns(ws, is, p, sh, l);
    let fs = choose|fs: Seq<Facts>| cert_bt(ws, is, fs, sh);
    super::btrun::lemma_bt_stores(ws, is, fs, sh, e, c0, mem, k);
}

/// [`check_bt_program`] over little-endian bytes, as the C API reads its
/// writable pages back (JS5): the layout when [`bt_program_code`] holds of
/// the words the bytes are.
pub fn check_bt_bytes(code: &[u8], p: &Program<u8>, bt: &BtCode) -> (r: Option<BtLayout>)
    ensures
        r matches Some(l) ==> code@.len() % 4 == 0 && bt_program_code(le_words(code@), *p, bt.shape, l),
{
    if !code.len().is_multiple_of(4) || code.len() > 0x10_0000 {
        return None;
    }
    let n = code.len() / 4;
    let mut ws: Vec<u32> = Vec::with_capacity(n);
    let mut i = 0;
    while i < n
        invariant
            n == code@.len() / 4,
            code@.len() % 4 == 0,
            code@.len() <= 0x10_0000,
            i <= n,
            ws@.len() == i,
            forall|q: int| 0 <= q < i ==> #[trigger] ws@[q] == super::check::le_word(code@, q),
        decreases n - i,
    {
        let w = (code[4 * i] as u32) | ((code[4 * i + 1] as u32) << 8) | ((code[4 * i + 2] as u32) << 16) | ((code[4 * i
            + 3] as u32) << 24);
        ws.push(w);
        i += 1;
    }
    assert(ws@ =~= le_words(code@));
    check_bt_program(&ws, p, bt)
}

/// The little-endian bytes of the words `ws`, as the C API maps them.
fn le_bytes(ws: &Vec<u32>) -> (r: Vec<u8>)
    requires
        ws@.len() <= 0x3_FFFF,
    ensures
        r@.len() == 4 * ws@.len(),
        r@.len() % 4 == 0,
        le_words(r@) == ws@,
{
    let n = ws.len();
    let mut bytes: Vec<u8> = Vec::with_capacity(4 * n);
    let mut i = 0;
    while i < n
        invariant
            n == ws@.len(),
            i <= n,
            bytes@.len() == 4 * i,
            n <= 0x3_FFFF,
            forall|q: int| 0 <= q < i ==> #[trigger] super::check::le_word(bytes@, q) == ws@[q],
        decreases n - i,
    {
        let w = ws[i];
        let ghost before = bytes@;
        let b0 = w & 0xFF;
        let b1 = (w >> 8) & 0xFF;
        let b2 = (w >> 16) & 0xFF;
        let b3 = (w >> 24) & 0xFF;
        assert(b0 | (b1 << 8) | (b2 << 16) | (b3 << 24) == w) by (bit_vector)
            requires
                b0 == w & 0xFF,
                b1 == (w >> 8) & 0xFF,
                b2 == (w >> 16) & 0xFF,
                b3 == (w >> 24) & 0xFF,
        ;
        assert(b0 < 256 && b1 < 256 && b2 < 256 && b3 < 256) by (bit_vector)
            requires
                b0 == w & 0xFF,
                b1 == (w >> 8) & 0xFF,
                b2 == (w >> 16) & 0xFF,
                b3 == (w >> 24) & 0xFF,
        ;
        bytes.push(b0 as u8);
        bytes.push(b1 as u8);
        bytes.push(b2 as u8);
        bytes.push(b3 as u8);
        proof {
            assert forall|q: int| 0 <= q < i + 1 implies #[trigger] super::check::le_word(bytes@, q) == ws@[q] by {
                if q < i {
                    assert(bytes@[4 * q] == before[4 * q] && bytes@[4 * q + 1] == before[4 * q + 1] && bytes@[4 * q + 2]
                        == before[4 * q + 2] && bytes@[4 * q + 3] == before[4 * q + 3]);
                    assert(super::check::le_word(before, q) == ws@[q]);
                } else {
                    assert(bytes@[4 * q] as u32 == b0 && bytes@[4 * q + 1] as u32 == b1 && bytes@[4 * q + 2] as u32 == b2
                        && bytes@[4 * q + 3] as u32 == b3);
                }
            }
        }
        i += 1;
    }
    assert(le_words(bytes@) =~= ws@);
    bytes
}

/// A program's code as `btemit::emit` makes it, ready to map: its words
/// as little-endian bytes, which the invariant proves certified and the
/// encoder's code for the program with the layout (`bt_program_code`),
/// with the shape, the class map and the layout they were made with; on
/// x86-64 with the `x86-jit` feature, also the x86-64 placement of the
/// same operations (`btemit::encode_x64`), which the invariant proves
/// `op::x64::xbtn::x64_bt_program_code`. Only [`BtPlan::emit`] makes
/// one; the C API maps its bytes with no check (`exec::new_bt_map`).
// Its ghost fields have no `Debug`.
#[allow(missing_debug_implementations)]
pub struct BtEncoded {
    bytes: Vec<u8>,
    code: BtCode,
    fold: Vec<u8>,
    x64: Option<Vec<u8>>,
    #[cfg_attr(not(verus_keep_ghost), allow(dead_code))]
    lay: Ghost<BtLayout>,
    #[cfg_attr(not(verus_keep_ghost), allow(dead_code))]
    prog: Ghost<Program<u8>>,
}

impl BtEncoded {
    /// The bytes are the code's words, certified and the encoder's code
    /// for the program with this layout and shape, carrying no value of
    /// the pattern's but class indices, site ids, statuses and a wide
    /// caseless item's member units (`templates::wide_unit`) (JS7); the
    /// class map is the layout's, and the sizes are a block's.
    #[verifier::type_invariant]
    spec fn inv(&self) -> bool {
        &&& self.bytes@.len() % 4 == 0
        &&& le_words(self.bytes@) == self.code.words@
        &&& bt_program_code(self.code.words@, self.prog@, self.code.shape, self.lay@)
        &&& words_lowered(self.code.words@, self.ctx_view())
        &&& self.code.classes@ == self.lay@.cls@
        &&& self.code.vlo == self.lay@.vlo && self.code.vspan == self.lay@.vspan
        &&& self.code.vlo2 == self.lay@.vlo2 && self.code.vspan2 == self.lay@.vspan2
        &&& self.lay@.cls@.len() == 256
        &&& self.fold@ == self.lay@.fold@
        &&& self.fold@.len() == 256
        &&& self.x64 matches Some(xb) ==> x64_bt_program_code(
            xb@,
            self.prog@,
            self.code.shape,
            self.lay@,
            self.ctx_view(),
        )
    }

    /// The x86-64 bytes of the same operations, proved to answer as the
    /// program when called as System V calls `BtEntry`
    /// (`op::x64::xbtn::x64_bt_program_code`), when [`BtPlan::emit`] made
    /// them.
    pub fn x64_bytes(&self) -> (r: Option<&[u8]>)
        ensures
            r matches Some(xb) ==> x64_bt_program_code(
                xb@,
                self.prog_view(),
                self.shape_view(),
                self.lay_view(),
                self.ctx_view(),
            ),
    {
        proof {
            use_type_invariant(self);
        }
        match &self.x64 {
            Some(xb) => Some(xb.as_slice()),
            None => None,
        }
    }

    /// The bytes.
    pub closed spec fn bytes_view(&self) -> Seq<u8> {
        self.bytes@
    }

    /// What the words may carry (JS7): the code's class and site counts.
    pub closed spec fn ctx_view(&self) -> Ctx {
        Ctx { classes: self.code.nclasses as int, sites: self.code.nsites as int }
    }

    /// The program the code is of.
    pub closed spec fn prog_view(&self) -> Program<u8> {
        self.prog@
    }

    /// The layout.
    pub closed spec fn lay_view(&self) -> BtLayout {
        self.lay@
    }

    /// The shape.
    pub closed spec fn shape_view(&self) -> Shape {
        self.code.shape
    }

    /// The bytes.
    pub fn bytes(&self) -> (r: &[u8])
        ensures
            r@ == self.bytes_view(),
    {
        self.bytes.as_slice()
    }

    /// The shape.
    pub fn shape(&self) -> (r: Shape)
        ensures
            r == self.shape_view(),
    {
        self.code.shape
    }

    /// The class map (the layout's).
    pub fn classes(&self) -> (r: &Vec<u8>)
        ensures
            r@ == self.lay_view().cls@,
            r@.len() == 256,
    {
        proof {
            use_type_invariant(self);
        }
        &self.code.classes
    }

    /// The fold table (BT-ref-i): the 256 bytes past the vector skip's
    /// constants, at `btcheck::FOLD` past the class map.
    pub fn fold_bytes(&self) -> (r: &Vec<u8>)
        ensures
            r@ == self.lay_view().fold@,
            r@.len() == 256,
    {
        proof {
            use_type_invariant(self);
        }
        &self.fold
    }

    /// The 64 bytes the class map is followed by: the vector skip's
    /// constants ([`bt_vk`]).
    pub fn vk_bytes(&self) -> (r: Vec<u8>)
        ensures
            r@ == bt_vk(self.lay_view()),
        r@.len() == 64,
    {
        proof {
            use_type_invariant(self);
        }
        vk_from(self.code.vlo, self.code.vspan, self.code.vlo2, self.code.vspan2, Ghost(self.lay@))
    }

    /// The code as the encoder's words, for tests that map a mutant of it
    /// through the checker.
    pub fn code(&self) -> (r: &BtCode)
        ensures
            r.shape == self.shape_view(),
    {
        &self.code
    }

    /// What the invariant proves of the bytes (no code: it is ghost).
    #[inline(always)]
    pub fn lemma_code(&self)
        ensures
            self.bytes_view().len() % 4 == 0,
            bt_program_code(le_words(self.bytes_view()), self.prog_view(), self.shape_view(), self.lay_view()),
            words_lowered(le_words(self.bytes_view()), self.ctx_view()),
            self.lay_view().cls@.len() == 256,
    {
        proof {
            use_type_invariant(self);
        }
    }
}

/// A program's code as the VM keeps it beside the C API's mapping: the
/// layout and the shape `btemit::emit` made the words with (the words
/// and the program are ghost). The block is filled from them.
pub(crate) struct BtPlan {
    lay: BtLayout,
    #[cfg_attr(not(verus_keep_ghost), allow(dead_code))]
    shape: Shape,
    #[cfg_attr(not(verus_keep_ghost), allow(dead_code))]
    ws: Ghost<Seq<u32>>,
    #[cfg_attr(not(verus_keep_ghost), allow(dead_code))]
    prog: Ghost<Program<u8>>,
    #[cfg_attr(not(verus_keep_ghost), allow(dead_code))]
    src: Ghost<Program<u8>>,
    /// Built from the wide view's copy ([`BtPlan::emit_view`]): the code
    /// decodes the wide characters it meets rather than bail at them. A
    /// route's fact (`vm::bt::attempt_in`), which no proof reads.
    view: bool,
    /// The code is laid out with verbs: the plan's program is not plain
    /// ([`BtPlan::verbs`], BT-R-utf, #1784). A proof reads it through
    /// [`BtPlan::spec_verbs`], closed, so that the program's plainness is
    /// not unfolded where only the flag is asked.
    verbs: bool,
}

impl BtPlan {
    /// The words are certified and are the encoder's code for the program
    /// with this layout and shape (`bt_program_code`).
    #[verifier::type_invariant]
    spec fn inv(&self) -> bool {
        &&& bt_program_code(self.ws@, self.prog@, self.shape, self.lay)
        &&& self.src@ == self.prog@ || plan_view(self.src@, self.prog@)
        &&& self.verbs == !crate::vm::spec_nl::plain_nl(self.prog@)
        // BT-mark part 3: with the mark's words in a program that sets one
        // (`btsim::nv`, `btsim::d0`).
        &&& nv(self.lay.lay()) <= super::btenc::MAX_VARS
        &&& self.lay.data@.len() <= 0x1000
        &&& self.shape.fw as int == 4 + nv(self.lay.lay())
        &&& self.shape.bw as int == d0(self.lay.lay()) + self.lay.data@.len()
        &&& self.shape.slo == B_END
        &&& self.shape.shi as int == d0(self.lay.lay())
    }

    /// The words.
    pub(crate) closed spec fn words(&self) -> Seq<u32> {
        self.ws@
    }

    /// The program the words were checked against.
    pub(crate) closed spec fn prog8(&self) -> Program<u8> {
        self.prog@
    }

    /// The layout.
    pub(crate) closed spec fn spec_lay(&self) -> BtLayout {
        self.lay
    }

    /// The shape.
    pub(crate) closed spec fn spec_shape(&self) -> Shape {
        self.shape
    }

    /// The program the plan's code answers for: the plan's own program
    /// ([`BtPlan::emit`]) or, for the code of a wide view's copy
    /// ([`BtPlan::emit_view`]), the program it is the view of, whose
    /// answers the copy's are ([`plan_view`], [`lemma_wcopy_searched`]).
    pub(crate) closed spec fn src(&self) -> Program<u8> {
        self.src@
    }

    /// What the invariant says of [`BtPlan::src`]: the plan's program, or
    /// one whose wide view's copy the plan's program is ([`plan_view`]),
    /// so that the plan's answers ([`bt_searched`]) are its
    /// ([`lemma_wcopy_searched`]).
    #[inline(always)]
    // S-jit-9's step (`vm::bt::run_bt`'s text): no exec caller.
    #[allow(dead_code)]
    pub(crate) fn lemma_src(&self)
        ensures
            self.src() == self.prog8() || plan_view(self.src(), self.prog8()),
        no_unwind
    {
        proof {
            use_type_invariant(self);
        }
    }

    /// `vm`'s code ([`BtPlan::emit_prog`]): the plan's program and
    /// [`BtPlan::src`] are `vm`'s.
    pub(crate) fn emit(vm: &crate::vm::verify::VerifiedProgram<u8>, ctx: Vec<i64>) -> (r: Option<(BtEncoded, BtPlan)>)
        requires
            crate::vm::bt::utf_looks(vm.program()),
            super::btscope::ctx_given(vm.program(), ctx@),
        ensures
            r matches Some((e, b)) ==> b.words() == le_words(e.bytes_view()) && b.prog8() == vm.program()
                && e.prog_view() == vm.program() && b.src() == vm.program() && b.spec_shape() == e.shape_view()
                && b.spec_lay() == e.lay_view(),
    {
        vm.verified();
        proof {
            // `btwide::last_ok`: `wf_ranges` gives the last instruction's targets.
            assert(crate::vm::verify::inst_ok(&vm.program(), vm.program().insts@.len() - 1));
        }
        Self::emit_prog(vm.as_program(), ctx, Ghost(vm.program()), false)
    }

    /// The code of `w`, the copy of the wide view of `vm`'s program
    /// (BT-wide option b, #1825; `btwide::wview_route`): the plan's
    /// program is `w`, its [`BtPlan::src`] `vm`'s, whose answers the
    /// code's are ([`lemma_wcopy_searched`]). The layout takes `w`'s
    /// context map (`btscope::ctx_of`), empty for a plain program.
    pub(crate) fn emit_view(vm: &crate::vm::verify::VerifiedProgram<u8>, w: &Program<u8>) -> (r: Option<(BtEncoded, BtPlan)>)
        requires
            plan_view(vm.program(), *w),
            crate::vm::bt::utf_looks(*w),
        ensures
            r matches Some((e, b)) ==> b.words() == le_words(e.bytes_view()) && b.prog8() == *w && e.prog_view() == *w
                && b.src() == vm.program() && b.spec_shape() == e.shape_view() && b.spec_lay() == e.lay_view(),
    {
        vm.verified();
        proof {
            super::btwide::lemma_wf_copy(vm.program(), *w);
        }
        // A condition's or a counted group's program (BT-refu-wide-cv,
        // #1924) is laid out with its context map, as one with verbs
        // (`btscope::ctx_of`); a plain one's is empty.
        let ctx = super::btscope::ctx_of(w);
        Self::emit_prog(w, ctx, Ghost(vm.program()), true)
    }

    /// `p`'s code as `btemit::emit` makes it, ready to map, and its plan:
    /// the words are certified and are the encoder's code for `p` with the
    /// plan's layout (`bt_program_code`), as `emit` ensures, and the plan's
    /// layout and shape are the code's. On x86-64 with the `x86-jit`
    /// feature, [`BtPlan::emit_with_x64`]'s, which carries the x86-64
    /// bytes the C API maps there. `ctx` is the program's context map
    /// (`vm::bt::bt_covered` built it), which the layout keeps for a
    /// program with a verb.
    fn emit_prog(p: &Program<u8>, ctx: Vec<i64>, Ghost(src): Ghost<Program<u8>>, view: bool) -> (r: Option<(BtEncoded, BtPlan)>)
        requires
            super::btwide::wf_ranges_w(p),
            crate::vm::bt::utf_looks(*p),
            super::btscope::ctx_given(*p, ctx@),
            src == *p || plan_view(src, *p),
        ensures
            r matches Some((e, b)) ==> b.words() == le_words(e.bytes_view()) && b.prog8() == *p && e.prog_view() == *p
                && b.src() == src && b.spec_shape() == e.shape_view() && b.spec_lay() == e.lay_view(),
    {
        if cfg!(all(target_arch = "x86_64", feature = "x86-jit")) {
            return Self::emit_with_x64(p, ctx, Ghost(src), view);
        }
        let (code, l, ..) = match super::btemit::emit(p, ctx) {
            Some(x) => x,
            None => return None,
        };
        let bytes = le_bytes(&code.words);
        let ws = Ghost(code.words@);
        let shape = code.shape;
        let ghost lay = l;
        // The fold table (BT-ref-i), which the C API puts past the vector
        // constants: the 256 bytes of the tables' map (`btsim::fold_is`,
        // which `btemit::emit` ensures).
        let fold = l.fold.clone();
        assert(fold@ =~= lay.fold@);
        let e = BtEncoded { bytes, code, fold, x64: None, lay: Ghost(lay), prog: Ghost(*p) };
        let verbs = crate::vm::bt::has_verb(p);
        Some((e, BtPlan { lay: l, shape, ws, prog: Ghost(*p), src: Ghost(src), view, verbs }))
    }

    /// [`BtPlan::emit`]'s code on any architecture, with the x86-64
    /// placement of the same operations (`btemit::encode_x64`), which
    /// meets `op::x64::xbtn::x64_bt_program_code` (`BtEncoded`'s
    /// invariant); `None` as `btemit::emit` says or when memory for the
    /// bytes cannot be had.
    #[verifier::spinoff_prover]
    fn emit_with_x64(p: &Program<u8>, ctx: Vec<i64>, Ghost(src): Ghost<Program<u8>>, view: bool) -> (r: Option<(BtEncoded, BtPlan)>)
        requires
            super::btwide::wf_ranges_w(p),
            crate::vm::bt::utf_looks(*p),
            super::btscope::ctx_given(*p, ctx@),
            src == *p || plan_view(src, *p),
        ensures
            r matches Some((e, b)) ==> b.words() == le_words(e.bytes_view()) && b.prog8() == *p && e.prog_view() == *p
                && b.src() == src && b.spec_shape() == e.shape_view() && b.spec_lay() == e.lay_view(),
    {
        let (code, l, xb) = match super::btemit::encode_x64(p, ctx) {
            Some(x) => x,
            None => return None,
        };
        let bytes = le_bytes(&code.words);
        let ws = Ghost(code.words@);
        let shape = code.shape;
        let ghost lay = l;
        // The fold table: `btemit::encode_x64` ensures `btsim::fold_is`.
        let fold = l.fold.clone();
        assert(fold@ =~= lay.fold@);
        let e = BtEncoded { bytes, code, fold, x64: Some(xb), lay: Ghost(lay), prog: Ghost(*p) };
        let verbs = crate::vm::bt::has_verb(p);
        Some((e, BtPlan { lay: l, shape, ws, prog: Ghost(*p), src: Ghost(src), view, verbs }))
    }

    /// Whether the code is the wide view's copy's ([`BtPlan::emit_view`]).
    pub(crate) fn view(&self) -> bool {
        self.view
    }

    /// Whether the code is laid out with verbs (BT-R-utf, #1784): the
    /// plan's program is not plain, so its status 0 may carry a verb's
    /// outcome (`btnative::vanswer`). Code laid out plain for a program
    /// that is not (a lone UTF `\R`, the view's `NlWide`) carries none
    /// ([`nl_blk`], [`lemma_plan_searched`]).
    #[inline(always)]
    pub(crate) fn verbs(&self) -> (r: bool)
        ensures
            r == self.spec_verbs(),
            r == !crate::vm::spec_nl::plain_nl(self.prog8()),
        no_unwind
    {
        proof {
            use_type_invariant(self);
        }
        self.verbs
    }

    /// [`BtPlan::verbs`]: `!plain_nl` of the plan's program, by the
    /// invariant ([`BtPlan::lemma_verbs`]).
    pub(crate) closed spec fn spec_verbs(&self) -> bool {
        self.verbs
    }

    /// What the invariant says of [`BtPlan::spec_verbs`].
    #[inline(always)]
    // The step `vm::bt::run_bt`'s text (S-jit-9) names: no exec caller.
    #[allow(dead_code)]
    pub(crate) fn lemma_verbs(&self)
        ensures
            self.spec_verbs() == !crate::vm::spec_nl::plain_nl(self.prog8()),
        no_unwind
    {
        proof {
            use_type_invariant(self);
        }
    }

    /// The layout.
    pub(crate) fn lay(&self) -> (r: &BtLayout)
        ensures
            *r == self.spec_lay(),
        no_unwind
    {
        &self.lay
    }

    /// The block's words: the variables' end, `B_LAST` in a program that
    /// sets a mark, and the data's. The shape's, which the invariant
    /// relates to the layout (#2113: no test of the mark flag).
    #[inline(always)]
    pub(crate) fn block_words(&self) -> (r: usize)
        ensures
            r == d0(self.spec_lay().lay()) + self.spec_lay().lay().data.len(),
            r <= 0x2000,
    {
        self.lemma_sizes();
        self.shape.bw as usize
    }

    /// The block's first data word ([`d0`]): past the variables and, in a
    /// program that sets a mark, `B_LAST`. The shape's (#2113).
    #[inline(always)]
    pub(crate) fn data_start(&self) -> (r: usize)
        ensures
            r == d0(self.spec_lay().lay()),
            r + self.spec_lay().lay().data.len() <= 0x2000,
        no_unwind
    {
        self.lemma_sizes();
        self.shape.shi as usize
    }

    /// A frame's words. The shape's (#2113).
    pub(crate) fn frame_words(&self) -> (r: usize)
        ensures
            r == 4 + nv(self.spec_lay().lay()),
            5 <= r <= 4 + super::btenc::MAX_VARS,
    {
        self.lemma_sizes();
        self.shape.fw as usize
    }

    /// What the invariant gives of the sizes: the words and the program,
    /// the layout's variables (at most `btenc::MAX_VARS`), and the shape's block and
    /// frame words.
    #[inline(always)]
    pub(crate) fn lemma_sizes(&self)
        ensures
            bt_program_code(self.words(), self.prog8(), self.spec_shape(), self.spec_lay()),
            self.spec_lay().nslots + self.spec_lay().nregs + 1 <= super::btenc::MAX_VARS,
            self.spec_lay().data@.len() <= 0x1000,
            self.spec_lay().lay().nslots == self.spec_lay().nslots,
            self.spec_lay().lay().nregs == self.spec_lay().nregs,
            self.spec_lay().lay().data.len() == self.spec_lay().data@.len(),
            nv(self.spec_lay().lay()) <= super::btenc::MAX_VARS,
            self.spec_lay().lay().mark == self.spec_lay().mark,
            // BT-mark part 3: the mark's words in a program that sets one.
            !self.spec_lay().mark ==> nv(self.spec_lay().lay()) == self.spec_lay().nslots + self.spec_lay().nregs + 1,
            // BT-link: and the call link's word in a program with
            // recursion (`btsim::blink`), past the mark's words since
            // BT-mark-rec (#2328).
            self.spec_lay().lay().rec == self.spec_lay().rec,
            !self.spec_lay().mark ==> d0(self.spec_lay().lay()) == V0 + nv(self.spec_lay().lay()) + (if self.spec_lay().rec {
                1int
            } else {
                0int
            }),
            !self.spec_lay().mark ==> vstart(self.spec_lay().lay()) == V0 + nv(self.spec_lay().lay()) - 1,
            self.spec_lay().mark ==> nv(self.spec_lay().lay()) == self.spec_lay().nslots + self.spec_lay().nregs + 2,
            self.spec_lay().mark ==> d0(self.spec_lay().lay()) == V0 + nv(self.spec_lay().lay()) + 1 + (if self.spec_lay().rec {
                1int
            } else {
                0int
            }),
            vstart(self.spec_lay().lay()) == V0 + self.spec_lay().nslots + self.spec_lay().nregs,
            self.spec_shape().fw == 4 + nv(self.spec_lay().lay()),
            self.spec_shape().bw == d0(self.spec_lay().lay()) + self.spec_lay().lay().data.len(),
            self.spec_shape().slo == B_END,
            self.spec_shape().shi == d0(self.spec_lay().lay()),
        no_unwind
    {
        proof {
            use_type_invariant(self);
        }
    }
}

} // verus!
