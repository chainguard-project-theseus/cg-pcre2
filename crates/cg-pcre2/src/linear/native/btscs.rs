//! BT-scs (#1917): `(*scan_substring:` in native backtracking code,
//! outside UTF mode, for the programs `spec_scs::scs_prog` admits (VS-scs,
//! #1851, verus/theorems/JIT-LOOK-scs.md), on BT-send's writable subject
//! end (#1911: x1 the current end, x12 the whole length).
//!
//! Work in progress (verus/theorems/JIT-LOOK-scs-bt.md): this module
//! holds the templates, each an opaque spec fn with its own length
//! lemma, their builders, certificates (JS1, JS2), JS7 and flags lemmas,
//! and JS3' under `btsim::BtLay::scs` ([`lemma_scs_sim`],
//! [`lemma_bt_entry_x12`]). No layout sets the flag yet ([`scs_flag`]),
//! so no program's code changes and the census does not move.
//!
//! - **Frames.** A scan_substring's mark is an ordinary group mark at its
//!   `LookStart`'s site. A restore marker (`spec_scs::restore_mark`) is a
//!   frame of the restore site ([`rsite`], `l.c0 - 2`, an ordinary site,
//!   so below the marks' and passed over by a group end's scan, as
//!   `spec::passed` passes over a restore marker), whose third word holds
//!   the subject end it puts back (stored from x1, [`rpush_insns`]). Its
//!   position word is a position at most the end in force when it is
//!   popped, which the backtrack routine bounds as for any frame. The
//!   closed marker is btnapl's (`btnapl::closed_enc`, `l.c0 - 1`).
//! - **The start** ([`sstart_insns`]): the charge of the two steps
//!   `spec_scs::scs_cost` takes past the head's; the first set group of
//!   the list (`btsim::clist_insns`, x15 its start and x14 its end; none
//!   set: backtrack); the bounds `spec_scs::scs_step` asks (the floor,
//!   `from <= to`, and `to` within the current end; else bail, the VM's
//!   `INTERNAL`); the mark pushed; the position moved to `from`; a call
//!   charged; the restore frame of the current end pushed; and the end
//!   lowered to `to` (`cmp x11, x1; b.hi; mov x1, x11`, BT-send's guard).
//! - **The end** ([`send_insns`]): a call charged; the restore frame of
//!   the scanned end pushed (its position the scanned view's, so within
//!   the end in force whenever it is popped); btnapl's scan to the topmost
//!   open mark (`spec_napl::top_open`), which must be this lookaround's,
//!   with a restore frame just above it, reached through two guarded moves
//!   of the frame top up and the pop guard down (so that its loads are in
//!   the region), whose end is kept in `B_END`; the frame top back at the
//!   mark; the mark's position into x2; the outer end put back (`cmp x11,
//!   x12; b.hi; mov x1, x11`) and the position bounded by it; every popped
//!   frame pushed back; the closed frame pushed. Each push takes a charged
//!   call, so the start and the end charge more than `spec_scs::scs_cost`;
//!   a bail answers nothing (JS8).
//! - **The restore site's resume** ([`rs_res_insns`]): the backtrack
//!   routine has the frame's third word in x14; the end put back from it,
//!   a charged step, and backtrack on, as `spec::vm_back_cs` pops a
//!   restore marker over `spec_scs::back_view`.
//! - **The entry stub** ([`x12_stub_insns`]): x12 the whole length
//!   (`mov x12, x1`) before the match calls' load, as BT-send's
//!   `btcheck::x12_ok` asks of a layout with `Shape::x12`.
//!
//! The restore frame's push stores x1 (`str x1, [x6, #16]`, `FrStr { t:
//! 1, k: 2 }`; x86-64 `mov [rax+16], rsi`): no other instruction copies
//! x1 to a register a store takes. BT-sx1 (#1920) admits that one form in
//! `check::wf_bt`'s `FrStr` row, with no new fact in the certificate
//! (`btcheck::ok_bt`'s `FrStr` arm reads no register).

use vstd::prelude::*;

#[cfg(verus_keep_ghost)]
use super::btcert::{at_f, bd, chg_f, gf, hd, lctx, lemma_br, lok, lp, push_f, pushed, rs};
#[cfg(verus_keep_ghost)]
use super::btcheck::{Facts, Shape};
use super::btenc::MAX_CAPS;
#[cfg(verus_keep_ghost)]
use super::btenc::V0;
use super::btenc::{B_END, B_FLOOR, B_ZERO};
#[cfg(verus_keep_ghost)]
use super::btrecurse::repush_loop;
#[cfg(verus_keep_ghost)]
use super::btsim::{
    BtLay, b_to, bail_pc, bc, cbx, chg_insns, clist_insns, fsb_l, gmove_insns, nv, push_insns,
    push_len, snap_insns,
};
use super::btvalidate::{BtLayout, b_to_x, bc_x, cbx_x, nv_x, push_b};
use super::check::Cond;
#[cfg(verus_keep_ghost)]
use super::check::Insn;
#[cfg(verus_keep_ghost)]
use super::emit::flags::lab;
use super::op::{Op, Ops};
#[cfg(verus_keep_ghost)]
use super::op::{aflag_at, aflags_in};
#[cfg(verus_keep_ghost)]
use super::sim::{at_code, lemma_at_code_split};
use crate::vm::prog::{Inst, LookKind, Program};
#[cfg(verus_keep_ghost)]
use crate::vm::spec::{ChoiceC, Config};

verus! {

// ---- The sites ----

/// The restore site: the ordinary site below btnapl's closed site
/// (`btnapl::csite`, `l.c0 - 1`), so below the calls' and the marks'.
pub(crate) open spec fn rsite(l: BtLay) -> int {
    l.c0 - 2
}

/// `ch` is a restore marker (`spec_scs::is_restore`) in a layout with the
/// flag set: the frames [`rs_enc`] describes (for `btnative::frame_enc`'s
/// arm, as `btnapl::closed_fr`). A layout with the flag has BT-napl's
/// (its closed frames, [`scs_lay_ok`]), so with `!l.napl` there is none,
/// as there is no closed frame.
pub(crate) open spec fn rs_fr(l: BtLay, ch: ChoiceC) -> bool {
    l.scs && l.napl && crate::vm::spec_scs::is_restore(ch)
}

/// A scan_substring's mark at `pc` (BT-scs): its `LookStart`'s, in a
/// layout with the flag (and BT-napl's, whose closed frames it reuses),
/// for `btnative::frame_enc`'s mark arm. Opaque, so that the lemmas that
/// unfold `frame_enc` do not carry it (open, it took
/// `btvlb::lemma_back_retry` to 69.4% and `btrecrun::lemma_end_call` to
/// 68.5%).
#[verifier::opaque]
pub(crate) open spec fn scs_mark(p: Program<u8>, l: BtLay, pc: int) -> bool {
    l.scs && l.napl && crate::vm::spec_scs::scs_at(p, pc)
}

/// The frame at word `b` of `fr` holds the restore marker whose snapshot
/// is `y` (`spec_scs::restore_mark`): its site the restore site; its
/// third word the end it puts back (`y.pos`); its position word a
/// position at most that end, which the backtrack routine reloads and
/// bounds (the scanned view's position at the push: `from` at a start,
/// the position at an end). Its `NOTEOL` and scanned bits (`y.pc`, below
/// -1) are not stored: a first cut reads no `NOTEOL` in a body
/// (bt-scs-plan 2.3 (a)).
pub(crate) open spec fn rs_enc(fr: Seq<int>, b: int, p: Program<u8>, l: BtLay, y: Config) -> bool {
    &&& rsite_ok(p, l)
    &&& fr[b] == rsite(l)
    &&& fr[b + 2] == y.pos
    &&& 0 <= fr[b + 1] <= y.pos
    &&& crate::vm::spec_scs::restore_pc(y.pc)
}

/// A restore frame pushed at frame `n` ([`rpush_insns`]) from the state
/// `cfg`, its position word `w1` within the end `len` it stores, holds
/// the restore marker of `cfg` and `len` ([`rs_enc`]), whatever its bits,
/// with `cfg`'s variables: the native side of `btnative::frame_enc`'s
/// arm for it (as `btnapl::lemma_closed_frame`).
pub(crate) proof fn lemma_restore_frame(
    fr: Seq<int>,
    p: Program<u8>,
    blk: Seq<int>,
    l: BtLay,
    cfg: Config,
    len: int,
    noteol: bool,
    in_scs: bool,
    n: int,
)
    requires
        l.scs,
        l.napl,
        rsite_ok(p, l),
        1 <= nv(l),
        0 <= n,
        (n + 1) * super::btnative::fw_l(l) <= fr.len(),
        super::btrun::vars_enc(blk, l, cfg),
        fr[n * super::btnative::fw_l(l)] == rsite(l),
        0 <= fr[n * super::btnative::fw_l(l) + 1] <= len,
        fr[n * super::btnative::fw_l(l) + 2] == len,
        forall|j: int| 0 <= j < nv(l) ==> #[trigger] fr[n * super::btnative::fw_l(l) + 4 + j] == blk[V0 + j],
    ensures
        ({
            let ch = crate::vm::spec_scs::restore_mark(cfg, len, noteol, in_scs);
            &&& rs_fr(l, ch)
            &&& rs_enc(fr, n * super::btnative::fw_l(l), p, l, crate::vm::spec::snap(ch))
            &&& forall|j: int|
                0 <= j < nv(l) ==> #[trigger] fr[n * super::btnative::fw_l(l) + 4 + j] == super::btnative::var_word(
                    l,
                    crate::vm::spec::snap(ch),
                    j,
                )
        }),
{
    let fw = super::btnative::fw_l(l);
    let b = n * fw;
    let ch = crate::vm::spec_scs::restore_mark(cfg, len, noteol, in_scs);
    let x = crate::vm::spec::snap(ch);
    assert(x == crate::vm::spec::moved(cfg, crate::vm::spec_scs::rs_pc(noteol, in_scs), len));
    assert(crate::vm::spec_scs::restore_pc(x.pc));
    assert(crate::vm::spec_scs::is_restore(ch));
    super::btnative::lemma_enc_words(blk, l, cfg);
    assert forall|j: int| 0 <= j < nv(l) implies #[trigger] fr[b + 4 + j] == super::btnative::var_word(l, x, j) by {
        assert(fr[b + 4 + j] == blk[V0 + j]);
        assert(blk[V0 + j] == super::btnative::var_word(l, cfg, j));
    }
}

/// The groups the scan_substring at `k` scans: its list's
/// (`spec_scs::scs_list`, an index into the program's lists), none for
/// any other instruction.
pub(crate) open spec fn scs_groups(p: Program<u8>, k: int) -> Seq<u32> {
    match p.insts@[k] {
        Inst::LookStart { look, .. } => match look.kind {
            LookKind::ScanSubstring { list } => if (list as int) < p.lists@.len() {
                p.lists@[list as int]@
            } else {
                seq![]
            },
            _ => seq![],
        },
        _ => seq![],
    }
}

/// Whether the instruction at `pc` is a scan_substring native code takes
/// (`spec_scs::scs_at`), computed: the admission's test, for
/// `vm::bt::bt_scan` and `btvalidate::layout_base`.
pub(crate) fn scs_at_x<U>(p: &Program<U>, pc: usize) -> (r: bool)
    ensures
        r == crate::vm::spec_scs::scs_at(*p, pc as int),
{
    let n = p.insts.len();
    if pc >= n {
        return false;
    }
    match p.insts[pc] {
        Inst::LookStart { look, end, cond_no } => {
            if cond_no.is_some() || look.atomic || look.negated || end as usize <= pc || end as usize >= n || !matches!(
                p.insts[end as usize],
                Inst::LookEnd
            ) {
                return false;
            }
            matches!(look.kind, LookKind::ScanSubstring { .. })
        },
        _ => false,
    }
}

/// The instruction at `k` has a template a scan_substring's program may
/// hold: one whose ways keep x1 to their landing ([`x1_tmpl`], a
/// `RepeatOne` but a `\R` one or a repeated literal (`btreplit`'s),
/// [`reps_x1`]; main's (A)), or a scan_substring's start
/// (`spec_scs::scs_at`) or a lookaround's end (this module's templates).
/// Anchors and word boundaries are [`x1_tmpl`]'s since #2047, and so are
/// conditions on the capture state, counted groups' tests and their
/// increments; a one-step lookahead's start is [`x1_look`]'s (#2047),
/// and so is a one-step lookbehind's but one with the wide guard (#2108);
/// a positive group lookaround's start is [`x1_grp`]'s (#2108 item 2:
/// BT-group's template, whose push and move keep x1; its `LookEnd` is
/// `btnaplg`'s, [`own_s`] asking a scan_substring's of the data word);
/// case-sensitive backreferences are [`x1_tmpl`]'s since #2097; the
/// unnamed `(*COMMIT)`, `(*PRUNE)` and `(*SKIP)` are [`cut_verb`]'s
/// (#2122). The rest (caseless backreferences, references to a
/// duplicated name, groups, empty-iteration checks, recursion
/// conditions, other verbs, `\R`, other lookarounds, ...) are left out.
/// (In this module, "a
/// repeat's but a `\R` one's" leaves the repeated literal out too.)
pub(crate) open spec fn scs_inst(p: Program<u8>, k: int) -> bool {
    let i = p.insts@[k];
    x1_tmpl(i) || (i is RepeatOne && k + 1 < p.insts@.len() && !(p.insts@[k + 1] is AnyNewline) && !(p.insts@[k
        + 1] is NlWide) && !(p.insts@[k + 1] is ExtGrapheme) && !(p.insts@[k + 1] is Literal) && !(p.insts@[k + 1] is PropWide))
        || crate::vm::spec_scs::scs_at(p, k) || i is LookEnd || (i is LookStart && crate::vm::spec::look1_at(p, k)
        && (crate::vm::spec_scs::ahead_inst(i) || !super::btlookn::look1_wide(p, k))) || g_start(p, k)
}

/// The instruction at `k` is a positive group lookaround's `LookStart`
/// (`spec::look_g_at`, not negated; #2108 item 2): BT-group's template
/// (`btgroup::lemma_group_step`), which pushes its mark (and a
/// lookbehind's moves the position back), reading no unit of the
/// subject.
pub(crate) open spec fn g_start(p: Program<u8>, k: int) -> bool {
    crate::vm::spec::look_g_at(p, k) && !p.insts@[k]->look.negated
}

/// [`g_start`]: the group starts whose ways `btnative::lemma_head_step`
/// shows to keep x1 up to their landing ([`x1_kept`]), in any layout; with
/// the bail class a lookahead's (BT-scs-u part b) and a lookbehind's, the
/// wide guard's (`btsim::gwide`, `btlookn::lemma_wguard_run`) too
/// (BT-scs-lbg, #2396). `l` stays for its callers.
pub(crate) open spec fn x1_grp(p: Program<u8>, l: BtLay, k: int) -> bool {
    g_start(p, k)
}

/// An [`x1_grp`] start is BT-group's (`btgroup::lemma_group_step`): no
/// one-step lookaround's part, none of `btnapl`'s templates (no
/// non-atomic, variable-length or scan_substring lookaround's).
pub(crate) proof fn lemma_x1_grp(p: Program<u8>, l: BtLay, k: int)
    requires
        x1_grp(p, l, k),
    ensures
        p.insts@[k] is LookStart,
        !super::btsim::look1_part(p, k),
        !super::btnapl::own_n(p, l, k),
{
    assert(!crate::vm::spec_napl::look_n_at(p, k));
    assert(!crate::vm::spec_scs::scs_at(p, k));
    assert(!super::btvlb::vlb_at(p, k));
}

/// [`scs_inst`], computed.
pub(crate) fn scs_inst_x(p: &Program<u8>, k: usize) -> (r: bool)
    requires
        k < p.insts@.len(),
    ensures
        r == scs_inst(*p, k as int),
{
    let i = p.insts[k];
    if super::btnapl::local_x(i) && !matches!(i, Inst::PropWide { .. }) {
        return true;
    }
    match i {
        Inst::Split { .. } | Inst::Jump(_) | Inst::Fail | Inst::Callout(_) | Inst::SetStart | Inst::Save(_)
        | Inst::Capture { .. } | Inst::RegSavePos { .. } | Inst::RegSet { .. } | Inst::Match | Inst::LookEnd
        | Inst::Assert(_) | Inst::WordBoundary { .. } | Inst::Repeat { .. } | Inst::RegIncr { .. }
        | Inst::Backref { caseless: false, .. } => true,
        Inst::Cond { cond, .. } => matches!(
            cond,
            crate::vm::prog::Condition::Group(_) | crate::vm::prog::Condition::GroupList(_)
        ),
        // A scan_substring's start, or a one-step lookahead's (#2047), or
        // a one-step lookbehind's but one with the wide guard (#2108), or
        // a positive group lookaround's (#2108 item 2).
        Inst::LookStart { look, .. } => scs_at_x(p, k) || (super::btenc::look1_x(p, k) && (matches!(
            look.kind,
            LookKind::Ahead
        ) || !super::btlookn::look1_wide_x(p, k))) || (super::btenc::look_g_x(p, k) && !look.negated),
        Inst::RepeatOne { .. } => k < p.insts.len() - 1 && !matches!(
            p.insts[k + 1],
            Inst::AnyNewline | Inst::NlWide | Inst::ExtGrapheme | Inst::Literal(_) | Inst::PropWide { .. }
        ),
        // An unnamed `(*COMMIT)`, `(*PRUNE)` or `(*SKIP)` (#2122).
        Inst::Verb { verb, name } => name.is_none() && matches!(
            verb,
            crate::vm::prog::Verb::Commit | crate::vm::prog::Verb::Prune | crate::vm::prog::Verb::Skip
        ),
        _ => false,
    }
}

/// `spec_scs::scs_hid`, computed: what `vm::bt::bt_scan`'s branch reads,
/// so that its loop does not unfold `scs_at`.
pub(crate) fn scs_hid_x<U>(p: &Program<U>, pc: usize) -> (r: bool)
    ensures
        r == crate::vm::spec_scs::scs_hid(*p, pc as int),
{
    let r = scs_at_x(p, pc);
    proof {
        reveal(crate::vm::spec_scs::scs_hid);
    }
    r
}

/// `spec_scs::scs_u`, computed (BT-scs-u route, #2380): outside UTF mode
/// true; in it, every verb an unnamed `(*COMMIT)`, `(*PRUNE)` or
/// `(*SKIP)` (`spec_scs::verbs_cps_only`, BT-look-verb-u, #2426; a
/// positive group lookbehind is admitted since BT-scs-lbg, #2396).
pub(crate) fn scs_u_x<U>(p: &Program<U>) -> (r: bool)
    ensures
        r == crate::vm::spec_scs::scs_u(*p),
{
    reveal(crate::vm::spec_scs::scs_u);
    !p.utf || crate::vm::spec_scs::verbs_cps_only_x(p)
}

/// `spec_scs::scs_prog`, computed: a scan_substring
/// ([`scs_at_x`]); no recursion, no assertion condition; no unnamed verb
/// but a `(*COMMIT)`, `(*PRUNE)` or `(*SKIP)` that `spec::rv_free` holds
/// at (#2122), no `(*ACCEPT)` named or not; no negative group,
/// non-atomic or variable-length lookaround (one-step ones are admitted:
/// lookaheads since #2047, lookbehinds since #2108; positive group ones
/// since #2108 item 2); and the witness invariant's programs
/// (`btnapl::wt_prog_x`). In UTF mode (BT-scs-u route, #2380) also
/// [`scs_u_x`] and `btnapl::napl_u_x`: no verb but an unnamed
/// `(*COMMIT)`, `(*PRUNE)` or `(*SKIP)` at which `spec::rv_free` holds
/// (`spec_scs::verbs_cps_only`, BT-look-verb-u, #2426), and
/// lookbehinds that read alike in both modes (positive group lookbehinds
/// too, since BT-scs-lbg-u, #2396). The admission's test, for
/// `btvalidate::layout_base`, with every instruction one the templates
/// take ([`scs_inst`]); `vm::bt::bt_scan` asks [`scs_prog_x`].
pub(crate) fn scs_x(p: &Program<u8>) -> (r: bool)
    ensures
        r ==> crate::vm::spec_scs::scs_prog(*p) && crate::vm::spec_scs::scs_u(*p) && crate::vm::spec_napl::napl_u(*p),
        r ==> forall|k: int| 0 <= k < p.insts@.len() ==> #[trigger] scs_inst(*p, k),
{
    if !scs_prog_x(p) {
        return false;
    }
    let n = p.insts.len();
    let mut k = 0;
    while k < n
        invariant
            n == p.insts@.len(),
            k <= n,
            forall|j: int| 0 <= j < k ==> #[trigger] scs_inst(*p, j),
        decreases n - k,
    {
        if !scs_inst_x(p, k) {
            return false;
        }
        k += 1;
    }
    true
}

/// `spec_scs::scs_prog`, computed, in either width ([`scs_x`] without
/// the templates' instruction check; in UTF mode with [`scs_u_x`] and
/// `btnapl::napl_u_x`, BT-scs-u route, #2380): `vm::bt::bt_scan`'s
/// test. Each unnamed verb takes one `btrecurse::rv_free_x` pass over the
/// program (#2122), so the test is the program's length times its verbs,
/// as `btrecurse::rec_alone_x` is. It runs at compile time only, and
/// `bt_scan` asks it only under 0x1000 instructions.
pub(crate) fn scs_prog_x<U>(p: &Program<U>) -> (r: bool)
    ensures
        r ==> crate::vm::spec_scs::scs_prog(*p) && crate::vm::spec_scs::scs_u(*p) && crate::vm::spec_napl::napl_u(*p),
{
    if super::btenc::has_look_c_x(p) || !scs_u_x(p) || !super::btnapl::napl_u_x(p) {
        return false;
    }
    let n = p.insts.len();
    let mut any = false;
    let mut k = 0;
    while k < n
        invariant
            n == p.insts@.len(),
            k <= n,
            crate::vm::spec_scs::scs_u(*p),
            crate::vm::spec_napl::napl_u(*p),
            forall|j: int|
                0 <= j < k && #[trigger] crate::vm::spec::look_g_at(*p, j) ==> !p.insts@[j]->look.negated,
            forall|j: int| 0 <= j < k ==> !#[trigger] crate::vm::spec_napl::look_n_at(*p, j),
            forall|j: int| 0 <= j < k ==> !#[trigger] crate::vm::spec_vlb::look_v_at(*p, j),
            forall|j: int| 0 <= j < k && #[trigger] crate::vm::spec::verb_kind(*p, j) is Some ==> crate::vm::spec::rv_verb(*p, j),
            forall|j: int| 0 <= j < k ==> !#[trigger] crate::vm::witness::is_accept(p.insts@[j]),
            forall|j: int| 0 <= j < k ==> !crate::vm::spec::recurse_inst(#[trigger] p.insts@[j]),
            any ==> !crate::vm::spec_scs::no_scs(*p),
        decreases n - k,
    {
        // An unnamed verb only as `spec::rv_verbs` admits it, and of
        // those only `(*COMMIT)`, `(*PRUNE)` and `(*SKIP)` (#2122): a
        // `(*THEN)` and its markers stay out.
        let vk = super::btscope::verb_kind_x(p, k);
        let bad_verb = vk != 0 && !((vk == 1 || vk == 2 || vk == 3) && super::btrecurse::rv_free_x(p, k));
        // #2108 item 2: a positive group lookaround is admitted; a
        // negative one, whose end backtracks, stays on the VM.
        if super::btenc::look_g_x(p, k) {
            if let Inst::LookStart { look, .. } = p.insts[k] {
                if look.negated {
                    return false;
                }
            }
        }
        if super::btnapl::look_n_x(p, k) || bad_verb || matches!(
            p.insts[k],
            Inst::Recurse { .. } | Inst::GroupEnd { .. }
        ) {
            return false;
        }
        match p.insts[k] {
            Inst::Verb { verb: crate::vm::prog::Verb::Accept, .. } => {
                return false;
            },
            Inst::LookStart { look, .. } => {
                if let LookKind::Behind { min, max } = look.kind {
                    if min != max {
                        return false;
                    }
                }
            },
            _ => {},
        }
        if scs_at_x(p, k) {
            any = true;
        }
        k += 1;
    }
    if !any || !super::btnapl::wt_prog_x(p) {
        return false;
    }
    proof {
        reveal(crate::vm::spec_scs::scs_prog);
        assert(crate::vm::spec::no_accept(*p)) by {
            assert forall|j: int| 0 <= j < p.insts@.len() implies !#[trigger] crate::vm::spec::accept_at(*p, j) by {
                assert(!crate::vm::witness::is_accept(p.insts@[j]));
            }
        }
        assert(crate::vm::spec::rv_verbs(*p));
        assert(crate::vm::spec_napl::no_napl(*p));
    }
    true
}

// ---- The restore frame's push ----

/// The push at `q` of a frame of site `s` whose third word is the current
/// end, x1 (`btsim::push_insns` with `str x1` for `str x14` there): the
/// restore frames.
#[verifier::opaque]
pub(crate) open spec fn rpush_insns(q: int, s: int, l: BtLay) -> Seq<Insn> {
    seq![
        Insn::AddImm { d: 16, n: 6, imm: fsb_l(l) as u32 },
        Insn::CmpReg { n: 16, m: 7 },
        bc(q + 2, Cond::Hi, bail_pc()),
        Insn::FrStr { t: 13, k: 3 },
        Insn::SubsX13 { imm: l.fb as u32 },
        bc(q + 5, Cond::Lo, bail_pc()),
        Insn::Movz { t: 11, imm: s as u32 },
        Insn::FrStr { t: 11, k: 0 },
        Insn::FrStr { t: 2, k: 1 },
        Insn::FrStr { t: 1, k: 2 },
    ] + snap_insns(0, nv(l)) + seq![Insn::Mov { d: 6, s: 16 }]
}

/// [`rpush_insns`]' words: a push's.
pub(crate) proof fn lemma_rpush_len(q: int, s: int, l: BtLay)
    requires
        0 <= nv(l),
    ensures
        rpush_insns(q, s, l).len() == push_len(l),
{
    reveal(rpush_insns);
    super::btrun::lemma_snap_len(0, nv(l));
}

// ---- The start ----

/// The words of the bounds and the end's guard of [`sstart_insns`]: a
/// start's past its groups' tests and pushes.
pub(crate) open spec fn sstart_fixed() -> int {
    24
}

/// [`sstart_insns`]' bounds at `y`, past its group tests: the floor
/// word at most `from` (x15), `from` at most `to` (x14), `to` within the
/// current end.
pub(crate) open spec fn sstart_mid(y: int) -> Seq<Insn> {
    seq![
        Insn::LdrBlk { t: 11, k: B_FLOOR },
        Insn::CmpReg { n: 11, m: 15 },
        bc(y + 2, Cond::Hi, bail_pc()),
        Insn::CmpReg { n: 15, m: 14 },
        bc(y + 4, Cond::Hi, bail_pc()),
        Insn::AddImm { d: 11, n: 14, imm: 0 },
        Insn::CmpReg { n: 11, m: 1 },
        bc(y + 7, Cond::Hi, bail_pc()),
    ]
}

/// [`sstart_insns`]' last words at `p3`: the end lowered to `to` (x14),
/// the position bounded by it, on at `next`.
pub(crate) open spec fn sstart_tail(p3: int, next: int) -> Seq<Insn> {
    seq![
        Insn::AddImm { d: 11, n: 14, imm: 0 },
        Insn::CmpReg { n: 11, m: 1 },
        bc(p3 + 2, Cond::Hi, bail_pc()),
        Insn::Mov { d: 1, s: 11 },
        Insn::CmpX2X1,
        bc(p3 + 5, Cond::Hi, bail_pc()),
        b_to(p3 + 6, next),
    ]
}

/// [`sstart_insns`]' words for a list of `m` groups.
pub(crate) open spec fn sstart_len(l: BtLay, m: int) -> int {
    sstart_fixed() + 6 * m + 2 * push_len(l)
}

/// A scan_substring's `LookStart` at `k`, at `q` past its head's charge
/// (`spec_scs::scs_step`'s `LookStart` arm, for `spec_scs::scs_cost`'s
/// three steps, on the `Back` path too): two more charged; the first set
/// group of its list ([`scs_groups`], `btsim::clist_insns`: x15 its
/// start, x14 its end), none set to the backtrack routine; `from` below
/// the floor word, `from > to` or `to` past the current end to the bail
/// exit ([`sstart_mid`]); the mark pushed (a frame of the `LookStart`'s
/// site at the position); the position moved to `from`
/// (`btsim::gmove_insns`); a call charged (each push takes one: one more
/// than the step's, which the bail allows); the restore frame of the
/// current end pushed ([`rpush_insns`]); the end lowered to `to`
/// ([`sstart_tail`]); on at the next head.
#[verifier::opaque]
pub(crate) open spec fn sstart_insns(p: Program<u8>, l: BtLay, k: int, q: int) -> Seq<Insn> {
    let gs = scs_groups(p, k);
    let y = q + 2 + 6 * gs.len();
    let p1 = y + 8 + push_len(l);
    let p2 = p1 + 5;
    let p3 = p2 + 2 + push_len(l);
    chg_insns(q, 2) + clist_insns(q + 2, gs, 0, y, l.back) + sstart_mid(y) + push_insns(y + 8, l.site[k], l)
        + gmove_insns(p1) + chg_insns(p2, 1) + rpush_insns(p2 + 2, rsite(l), l) + sstart_tail(p3, l.heads[k + 1])
}

/// The words of `btsim::clist_insns` over `gs[i..]`: six a group.
pub(crate) proof fn lemma_clist_len(a: int, gs: Seq<u32>, i: int, yes: int, no: int)
    requires
        0 <= i <= gs.len(),
    ensures
        clist_insns(a, gs, i, yes, no).len() == 6 * (gs.len() - i),
    decreases gs.len() - i,
{
    if i < gs.len() {
        lemma_clist_len(a + 6, gs, i + 1, yes, no);
    }
}

/// [`sstart_insns`]' words.
pub(crate) proof fn lemma_sstart_len(p: Program<u8>, l: BtLay, k: int, q: int)
    requires
        0 <= nv(l),
    ensures
        sstart_insns(p, l, k, q).len() == sstart_len(l, scs_groups(p, k).len() as int),
{
    reveal(sstart_insns);
    let gs = scs_groups(p, k);
    let y = q + 2 + 6 * gs.len();
    let p1 = y + 8 + push_len(l);
    let p2 = p1 + 5;
    lemma_clist_len(q + 2, gs, 0, y, l.back);
    super::btrun::lemma_snap_len(0, nv(l));
    lemma_rpush_len(p2 + 2, rsite(l), l);
}

// ---- The end ----

/// [`send_insns`]' words.
pub(crate) open spec fn send_len(l: BtLay) -> int {
    72 + 2 * push_len(l)
}

/// [`send_mid`]'s words.
pub(crate) open spec fn send_mid_len() -> int {
    31
}

/// [`send_insns`]' words from the scan's end at `r + 18`: the site
/// checks (a mark below the lookarounds' to the scan's next round,
/// another lookaround's mark to the bail exit); then the frame above the
/// mark read: two guarded moves of the frame top up a frame, each with
/// its charged call (`add x16, x6, #FS; cmp x16, x7; b.hi; mov x6, x16`,
/// the frames above the mark are in place), then the pop guard down to
/// it (`sub x16, x6, #FS; cmp x16, x4; b.lo`), which puts it within the
/// region; its site the restore site, else the bail exit; its third word,
/// the outer end, into `B_END`; the frame top back down to the mark
/// (two pops); the mark's position into x2; x15 the zero word.
pub(crate) open spec fn send_mid(r: int, l: BtLay, ms: int) -> Seq<Insn> {
    let fs = fsb_l(l) as u32;
    seq![
        Insn::CmpImm { n: 9, imm: l.l0 as u32 },
        bc(r + 19, Cond::Lo, r + 1),
        Insn::CmpImm { n: 9, imm: ms as u32 },
        bc(r + 21, Cond::Ne, bail_pc()),
        Insn::SubsW8 { imm: 1 },
        bc(r + 23, Cond::Lo, bail_pc()),
        Insn::AddImm { d: 16, n: 6, imm: fs },
        Insn::CmpReg { n: 16, m: 7 },
        bc(r + 26, Cond::Hi, bail_pc()),
        Insn::Mov { d: 6, s: 16 },
        Insn::SubsW8 { imm: 1 },
        bc(r + 29, Cond::Lo, bail_pc()),
        Insn::AddImm { d: 16, n: 6, imm: fs },
        Insn::CmpReg { n: 16, m: 7 },
        bc(r + 32, Cond::Hi, bail_pc()),
        Insn::Mov { d: 6, s: 16 },
        Insn::SubImm { d: 16, n: 6, imm: fs },
        Insn::CmpReg { n: 16, m: 4 },
        bc(r + 36, Cond::Lo, bail_pc()),
        Insn::FrLdr { t: 9, k: 0 },
        Insn::CmpImm { n: 9, imm: rsite(l) as u32 },
        bc(r + 39, Cond::Ne, bail_pc()),
        Insn::FrLdr { t: 11, k: 2 },
        Insn::StrBlk { t: 11, k: B_END },
        Insn::Mov { d: 6, s: 16 },
        Insn::SubImm { d: 16, n: 6, imm: fs },
        Insn::CmpReg { n: 16, m: 4 },
        bc(r + 45, Cond::Lo, bail_pc()),
        Insn::Mov { d: 6, s: 16 },
        Insn::FrLdr { t: 2, k: 1 },
        Insn::LdrBlk { t: 15, k: B_ZERO },
    ]
}

/// [`send_insns`]' outer end put back at `t`: first the bail exit when
/// the mark is the top frame of the stack the end found (x14, the scan's
/// frames from the top down to the mark negated, is -2 there: the
/// frame above the mark is the restore frame the end pushed, where the
/// VM finds no restore marker above its mark and is `Stuck`); then the
/// outer end from `B_END`, against the whole length (`cmp x11, x12`,
/// BT-send's guard), into x1, the position (the mark's) bounded by it.
/// Opaque, so that the lemmas over the whole end carry its eight words
/// ([`lemma_send_back_len`]) and not its parts.
#[verifier::opaque]
pub(crate) open spec fn send_back(t: int) -> Seq<Insn> {
    send_top(t) + send_put(t + 2)
}

/// [`send_back`]'s words.
pub(crate) proof fn lemma_send_back_len(t: int)
    ensures
        send_back(t).len() == 8,
{
    reveal(send_back);
}

/// [`send_back`]'s first words at `t`: the bail exit when the mark is
/// the top frame of the stack the end found (`add x11, x14, #2; cbz
/// x11`), main's 21:10Z answer (a). TODO(#2047): a test of that case
/// (the mark found with no restore marker above it, the state model's
/// `Stuck`; the end bails to the VM), or a proof that no admitted
/// program reaches it.
pub(crate) open spec fn send_top(t: int) -> Seq<Insn> {
    seq![Insn::AddImm { d: 11, n: 14, imm: 2 }, cbx(t + 1, 11, false, bail_pc())]
}

/// [`send_back`]'s outer end put back at `t`, past [`send_top`].
pub(crate) open spec fn send_put(t: int) -> Seq<Insn> {
    seq![
        Insn::LdrBlk { t: 11, k: B_END },
        Insn::CmpReg { n: 11, m: 12 },
        bc(t + 2, Cond::Hi, bail_pc()),
        Insn::Mov { d: 1, s: 11 },
        Insn::CmpX2X1,
        bc(t + 5, Cond::Hi, bail_pc()),
    ]
}

/// A scan_substring's `LookEnd` at `q` past its head's charge
/// (`spec_scs::scs_step`'s `LookEnd` arm), `ms` its `LookStart`'s site: a
/// call charged for the first push; the restore frame of the scanned end
/// pushed ([`rpush_insns`]: its end x1, its position x2, both the scanned
/// view's), so that its position is within the end in force whenever it
/// is popped; then btnapl's scan (`btnapl::scan_n_insns`): a frame below
/// the lookarounds' marks' sites is passed over (a restore frame too, at
/// an ordinary site, as `spec::passed` passes a restore marker); a
/// lookaround's mark other than its own is `Stuck` (the bail exit). At its
/// own mark ([`send_mid`]): the frame above it, which must be a restore
/// frame ([`rsite`]; the VM's `is_restore(stack[t + 1])`), gives the outer
/// end, kept in `B_END`; the mark's position into x2; the outer end put
/// back ([`send_back`]); every popped frame pushed back
/// (`btrecurse::repush_loop`, the new restore frame among them); a call
/// charged; the closed frame pushed over them, its third word the frames
/// from it down to the mark, negated (x14, as btnapl's); on at `next`.
/// The charges are more than the step's (`spec_scs::scs_cost`), which the
/// bail allows.
#[verifier::opaque]
pub(crate) open spec fn send_insns(q: int, l: BtLay, ms: int, next: int) -> Seq<Insn> {
    let r = q + 2 + push_len(l);
    let a = r + 57;
    let d = a + 10;
    let g = d + 2 + push_len(l);
    chg_insns(q, 1) + rpush_insns(q + 2, rsite(l), l) + super::btnapl::scan_n_insns(r, l) + send_mid(r, l, ms)
        + send_back(r + 49) + repush_loop(a, l, d) + chg_insns(d, 1) + push_insns(d + 2, super::btnapl::csite(l), l)
        + seq![b_to(g, next)]
}

/// [`send_insns`]' words.
pub(crate) proof fn lemma_send_len(q: int, l: BtLay, ms: int, next: int)
    requires
        0 <= nv(l),
    ensures
        send_insns(q, l, ms, next).len() == send_len(l),
{
    reveal(send_insns);
    lemma_rpush_len(q + 2, rsite(l), l);
    lemma_send_back_len(q + 2 + push_len(l) + 49);
    super::btnapl::lemma_scan_n_len(q + 2 + push_len(l), l);
    super::btrun::lemma_snap_len(0, nv(l));
}

// ---- The restore site's resume ----

/// [`rs_res_insns`]' words.
pub(crate) open spec fn rs_res_len() -> int {
    9
}

/// The resume template of the restore site at `q`: the backtrack routine
/// has the frame's third word, the end it puts back, in x14; that end
/// against the whole length (`cmp x11, x12`, past it the bail exit) and
/// into x1; the position the routine restored bounded by it (it is: a
/// restore frame's position is its own view's, at most the end it puts
/// back); a charged step; backtrack on (`spec::vm_back_cs`'s `Mark` arm
/// over `spec_scs::back_view`).
#[verifier::opaque]
pub(crate) open spec fn rs_res_insns(l: BtLay, q: int) -> Seq<Insn> {
    seq![
        Insn::AddImm { d: 11, n: 14, imm: 0 },
        Insn::CmpReg { n: 11, m: 12 },
        bc(q + 2, Cond::Hi, bail_pc()),
        Insn::Mov { d: 1, s: 11 },
        Insn::CmpX2X1,
        bc(q + 5, Cond::Hi, bail_pc()),
    ] + chg_insns(q + 6, 1) + seq![b_to(q + 8, l.back)]
}

/// [`rs_res_insns`]' words.
pub(crate) proof fn lemma_rs_res_len(l: BtLay, q: int)
    ensures
        rs_res_insns(l, q).len() == rs_res_len(),
{
    reveal(rs_res_insns);
}

/// [`rs_res_insns`]' facts: the resume's (`btcert::rs`); the new end's
/// compare against the whole length (`f11`, BT-send's, under `Shape::x12`);
/// past the guard `e11`; past `mov x1, x11` the position's bound dropped
/// (`btcheck::moved1`), its compare's flags, and past its guard the
/// resume's facts again; the charge; `btcert::bd` at the branch.
pub(crate) open spec fn rs_res_f() -> Seq<Facts> {
    let f3 = Facts { e11: true, ..rs() };
    let f4 = Facts { le: false, ..f3 };
    seq![
        rs(),
        rs(),
        Facts { f11: true, ..rs() },
        f3,
        f4,
        Facts { fc: true, fx2: true, ..f4 },
    ] + chg_f(1, rs()) + seq![bd()]
}

/// The restore site's resume at `q` ([`rs_res_insns`]) is certified from
/// [`rs_res_f`] in a layout with x12 the whole length (`Shape::x12`).
#[verifier::spinoff_prover]
pub(crate) proof fn lemma_rs_res_cert(is: Seq<Insn>, fs: Seq<Facts>, sh: Shape, l: BtLay, q: int)
    requires
        lctx(is, fs, sh, l),
        sh.x12,
        l.back < q,
        at_code(is, q, rs_res_insns(l, q)),
        at_f(fs, q, rs_res_f()),
        q + rs_res_len() <= is.len(),
    ensures
        forall|x: int| q <= x < q + rs_res_len() ==> #[trigger] lok(is, fs, sh, x),
{
    reveal(rs_res_insns);
    let r = rs_res_insns(l, q);
    let ft = rs_res_f();
    let h = seq![
        Insn::AddImm { d: 11, n: 14, imm: 0 },
        Insn::CmpReg { n: 11, m: 12 },
        bc(q + 2, Cond::Hi, bail_pc()),
        Insn::Mov { d: 1, s: 11 },
        Insn::CmpX2X1,
        bc(q + 5, Cond::Hi, bail_pc()),
    ];
    let c = chg_insns(q + 6, 1);
    let tl = seq![b_to(q + 8, l.back)];
    assert(r == h + c + tl);
    lemma_at_code_split(is, q, h + c, tl);
    lemma_at_code_split(is, q, h, c);
    let fh = seq![
        rs(),
        rs(),
        Facts { f11: true, ..rs() },
        Facts { e11: true, ..rs() },
        Facts { le: false, ..Facts { e11: true, ..rs() } },
        Facts { fc: true, fx2: true, ..Facts { le: false, ..Facts { e11: true, ..rs() } } },
    ];
    assert(ft == fh + chg_f(1, rs()) + seq![bd()]);
    super::btcert::lemma_at_f_split(fs, q, fh + chg_f(1, rs()), seq![bd()]);
    super::btcert::lemma_at_f_split(fs, q, fh, chg_f(1, rs()));
    assert(fs[q + 8] == bd());
    lemma_br(q + 2, bail_pc());
    lemma_br(q + 5, bail_pc());
    assert forall|j: int| 0 <= j < 6 implies fs[q + j] == #[trigger] fh[j] && is[q + j] == h[j] by {
        super::btrun::lemma_at(is, q, h, j);
    }
    assert(fs[q + 6] == rs());
    super::btcert::lemma_chg(is, fs, sh, l, q + 6, 1, rs());
    super::btrun::lemma_at(is, q + 8, tl, 0);
    super::btcert::lemma_b_hd(is, fs, sh, l, q + 8, l.back, bd());
    assert(lok(is, fs, sh, q)) by {
        assert(fs[q + 1] == fh[1]);
    }
    assert(lok(is, fs, sh, q + 1)) by {
        assert(fs[q + 2] == fh[2]);
    }
    assert(lok(is, fs, sh, q + 2)) by {
        assert(fs[q + 3] == fh[3]);
    }
    assert(lok(is, fs, sh, q + 3)) by {
        assert(fs[q + 4] == fh[4]);
    }
    assert(lok(is, fs, sh, q + 4)) by {
        assert(fs[q + 5] == fh[5]);
    }
    assert(lok(is, fs, sh, q + 5));
    assert forall|x: int| q <= x < q + rs_res_len() implies #[trigger] lok(is, fs, sh, x) by {
        if x < q + 6 {
            assert(lok(is, fs, sh, q + (x - q)));
        }
    }
}

// ---- JS1 and JS2: the start's and the end's certificates ----

/// The restore frame's push at `q` ([`rpush_insns`]) from `s`, a call
/// charged and nothing of x16 or the flags known, is certified, given the
/// facts after it: `btcert::lemma_push`'s, with `str x1, [x6, #16]` for
/// `str x14` (`check::wf_bt`'s `FrStr` row, BT-sx1), which reads no
/// register the facts follow.
#[verifier::spinoff_prover]
pub(crate) proof fn lemma_rpush_cert(is: Seq<Insn>, fs: Seq<Facts>, sh: Shape, l: BtLay, q: int, st: int, s: Facts)
    requires
        lctx(is, fs, sh, l),
        0 <= st < 0x100,
        at_code(is, q, rpush_insns(q, st, l)),
        at_f(fs, q, push_f(l, s)),
        s == bd() || s == lp(),
        q + push_len(l) < is.len(),
        super::btcheck::sub(fs[q + push_len(l)], pushed(s)),
    ensures
        rpush_insns(q, st, l).len() == push_len(l),
        forall|pc: int| q <= pc < q + push_len(l) ==> #[trigger] lok(is, fs, sh, pc),
{
    reveal(rpush_insns);
    let n = nv(l);
    let t = rpush_insns(q, st, l);
    let ft = push_f(l, s);
    let h = seq![
        Insn::AddImm { d: 16, n: 6, imm: fsb_l(l) as u32 },
        Insn::CmpReg { n: 16, m: 7 },
        bc(q + 2, Cond::Hi, bail_pc()),
        Insn::FrStr { t: 13, k: 3 },
        Insn::SubsX13 { imm: l.fb as u32 },
        bc(q + 5, Cond::Lo, bail_pc()),
        Insn::Movz { t: 11, imm: st as u32 },
        Insn::FrStr { t: 11, k: 0 },
        Insn::FrStr { t: 2, k: 1 },
        Insn::FrStr { t: 1, k: 2 },
    ];
    let sn = snap_insns(0, n);
    let tl = seq![Insn::Mov { d: 6, s: 16 }];
    super::btrun::lemma_snap_len(0, n);
    assert(t == h + sn + tl);
    lemma_at_code_split(is, q, h + sn, tl);
    lemma_at_code_split(is, q, h, sn);
    lemma_br(q + 2, bail_pc());
    lemma_br(q + 5, bail_pc());
    let r = Facts { ad: true, room: true, ..s };
    assert forall|j: int| 3 <= j < push_len(l) implies #[trigger] fs[q + j] == r by {
        assert(fs[q + j] == ft[j]);
    }
    assert(super::btcheck::fsb(sh) == fsb_l(l));
    assert forall|j: int| 0 <= j < 10 implies #[trigger] lok(is, fs, sh, q + j) by {
        super::btrun::lemma_at(is, q, h, j);
        assert(fs[q + j] == ft[j]);
        assert(fs[q + (j + 1)] == ft[j + 1]);
    }
    assert forall|i: int| 0 <= i <= 2 * (n - 0) implies #[trigger] fs[q + 10 + i] == r by {
        assert(fs[q + (10 + i)] == r);
    }
    super::btcert::lemma_snap(is, fs, sh, l, q + 10, 0, r);
    super::btrun::lemma_at(is, q + 10 + 2 * n, tl, 0);
    assert(lok(is, fs, sh, q + 10 + 2 * n));
    assert forall|pc: int| q <= pc < q + push_len(l) implies #[trigger] lok(is, fs, sh, pc) by {
        if pc < q + 10 {
            assert(lok(is, fs, sh, q + (pc - q)));
        }
    }
}

/// A charge of `c` calls at `q` from `btcert::bd` is certified, `bd`
/// after it (btnapl's `lemma_chg_bd`, for any count).
proof fn lemma_chg_bd(is: Seq<Insn>, fs: Seq<Facts>, sh: Shape, l: BtLay, q: int, c: int)
    requires
        lctx(is, fs, sh, l),
        8 <= q,
        0 < c < 0x1000,
        at_code(is, q, chg_insns(q, c)),
        at_f(fs, q, chg_f(c, bd())),
        q + 2 < is.len(),
        fs[q + 2] == bd(),
    ensures
        lok(is, fs, sh, q),
        lok(is, fs, sh, q + 1),
{
    let t = chg_insns(q, c);
    let ft = chg_f(c, bd());
    lemma_br(q + 1, bail_pc());
    super::btrun::lemma_at(is, q, t, 0);
    super::btrun::lemma_at(is, q, t, 1);
    assert(fs[q + 0] == ft[0]);
    assert(fs[q + 1] == ft[1]);
    assert(lok(is, fs, sh, q + 0));
    assert(lok(is, fs, sh, q + 1));
}

/// [`sstart_mid`]'s facts: [`bd`], and past the compare with the end its
/// flags' fact.
pub(crate) open spec fn smid_f() -> Seq<Facts> {
    seq![bd(), bd(), bd(), bd(), bd(), bd(), bd(), Facts { f11: true, ..bd() }]
}

/// `btsim::gmove_insns`' facts from [`rs`] (`btcert::gmove_f` but its
/// last, the facts past it).
pub(crate) open spec fn sgm_f() -> Seq<Facts> {
    let m = Facts { le: false, ..rs() };
    seq![rs(), rs(), rs(), m, Facts { fc: true, fx2: true, ..m }]
}

/// [`sstart_tail`]'s facts from [`rs`]: the compare's, `e11` past its
/// guard, the position's bound dropped by `mov x1, x11`
/// (`btcheck::moved1`) and taken back by its guard.
pub(crate) open spec fn stail_f() -> Seq<Facts> {
    let m = Facts { le: false, ..rs() };
    seq![
        rs(),
        rs(),
        Facts { f11: true, ..rs() },
        Facts { e11: true, ..rs() },
        m,
        Facts { fc: true, fx2: true, ..m },
        rs(),
    ]
}

/// [`sstart_insns`]' facts for a list of `m` groups.
pub(crate) open spec fn sstart_f(l: BtLay, m: int) -> Seq<Facts> {
    chg_f(2, bd()) + super::btcert::same(6 * m, bd()) + smid_f() + push_f(l, bd()) + sgm_f() + chg_f(1, rs())
        + push_f(l, bd()) + stail_f()
}

/// [`sstart_insns`] at `q` is its parts, each at its word: the charge,
/// the group tests, the bounds, the mark's push, the move, the second
/// charge, the restore frame's push and the tail.
proof fn lemma_sstart_code_at(is: Seq<Insn>, p: Program<u8>, l: BtLay, k: int, q: int)
    requires
        at_code(is, q, sstart_insns(p, l, k, q)),
        1 <= nv(l),
    ensures
        ({
            let gs = scs_groups(p, k);
            let y = q + 2 + 6 * gs.len();
            let p1 = y + 8 + push_len(l);
            let p2 = p1 + 5;
            let p3 = p2 + 2 + push_len(l);
            &&& at_code(is, q, chg_insns(q, 2))
            &&& at_code(is, q + 2, clist_insns(q + 2, gs, 0, y, l.back))
            &&& at_code(is, y, sstart_mid(y))
            &&& at_code(is, y + 8, push_insns(y + 8, l.site[k], l))
            &&& at_code(is, p1, gmove_insns(p1))
            &&& at_code(is, p2, chg_insns(p2, 1))
            &&& at_code(is, p2 + 2, rpush_insns(p2 + 2, rsite(l), l))
            &&& at_code(is, p3, sstart_tail(p3, l.heads[k + 1]))
        }),
{
    reveal(sstart_insns);
    let gs = scs_groups(p, k);
    let m = gs.len() as int;
    let y = q + 2 + 6 * m;
    let p1 = y + 8 + push_len(l);
    let p2 = p1 + 5;
    let p3 = p2 + 2 + push_len(l);
    let ch = chg_insns(q, 2);
    let cl = clist_insns(q + 2, gs, 0, y, l.back);
    let md = sstart_mid(y);
    let ps = push_insns(y + 8, l.site[k], l);
    let gm = gmove_insns(p1);
    let c2 = chg_insns(p2, 1);
    let rp = rpush_insns(p2 + 2, rsite(l), l);
    let tl = sstart_tail(p3, l.heads[k + 1]);
    lemma_clist_len(q + 2, gs, 0, y, l.back);
    super::btrun::lemma_snap_len(0, nv(l));
    lemma_rpush_len(p2 + 2, rsite(l), l);
    assert(ps.len() == push_len(l));
    assert(sstart_insns(p, l, k, q) == ch + cl + md + ps + gm + c2 + rp + tl);
    lemma_at_code_split(is, q, ch + cl + md + ps + gm + c2 + rp, tl);
    lemma_at_code_split(is, q, ch + cl + md + ps + gm + c2, rp);
    lemma_at_code_split(is, q, ch + cl + md + ps + gm, c2);
    lemma_at_code_split(is, q, ch + cl + md + ps, gm);
    lemma_at_code_split(is, q, ch + cl + md, ps);
    lemma_at_code_split(is, q, ch + cl, md);
    lemma_at_code_split(is, q, ch, cl);
}

/// [`sstart_f`] at `q` is its parts' facts, each at its part's word: the
/// charge's, the group tests', the bounds', the mark's push, the move,
/// the second charge's, the restore frame's push and the tail's.
proof fn lemma_sstart_f_at(fs: Seq<Facts>, l: BtLay, q: int, m: int)
    requires
        at_f(fs, q, sstart_f(l, m)),
        0 <= m,
        1 <= nv(l),
    ensures
        ({
            let y = q + 2 + 6 * m;
            let p1 = y + 8 + push_len(l);
            let p2 = p1 + 5;
            let p3 = p2 + 2 + push_len(l);
            &&& at_f(fs, q, chg_f(2, bd()))
            &&& at_f(fs, q + 2, super::btcert::same(6 * m, bd()))
            &&& at_f(fs, y, smid_f())
            &&& at_f(fs, y + 8, push_f(l, bd()))
            &&& at_f(fs, p1, sgm_f())
            &&& at_f(fs, p2, chg_f(1, rs()))
            &&& at_f(fs, p2 + 2, push_f(l, bd()))
            &&& at_f(fs, p3, stail_f())
        }),
{
    let fch = chg_f(2, bd());
    let fcl = super::btcert::same(6 * m, bd());
    let fps = push_f(l, bd());
    let fc2 = chg_f(1, rs());
    assert(fps.len() == push_len(l));
    assert(fcl.len() == 6 * m);
    super::btcert::lemma_at_f_split(fs, q, fch + fcl + smid_f() + fps + sgm_f() + fc2 + fps, stail_f());
    super::btcert::lemma_at_f_split(fs, q, fch + fcl + smid_f() + fps + sgm_f() + fc2, fps);
    super::btcert::lemma_at_f_split(fs, q, fch + fcl + smid_f() + fps + sgm_f(), fc2);
    super::btcert::lemma_at_f_split(fs, q, fch + fcl + smid_f() + fps, sgm_f());
    super::btcert::lemma_at_f_split(fs, q, fch + fcl + smid_f(), fps);
    super::btcert::lemma_at_f_split(fs, q, fch + fcl, smid_f());
    super::btcert::lemma_at_f_split(fs, q, fch, fcl);
}

/// [`sstart_mid`] at `y` is certified from [`smid_f`], [`bd`] past it.
proof fn lemma_smid_cert(is: Seq<Insn>, fs: Seq<Facts>, sh: Shape, l: BtLay, y: int)
    requires
        lctx(is, fs, sh, l),
        8 <= y,
        at_code(is, y, sstart_mid(y)),
        at_f(fs, y, smid_f()),
        y + 8 < is.len(),
        fs[y + 8] == bd(),
    ensures
        forall|x: int| y <= x < y + 8 ==> #[trigger] lok(is, fs, sh, x),
{
    let t = sstart_mid(y);
    let ft = smid_f();
    lemma_br(y + 2, bail_pc());
    lemma_br(y + 4, bail_pc());
    lemma_br(y + 7, bail_pc());
    assert forall|j: int| 0 <= j < 8 implies fs[y + j] == #[trigger] ft[j] && is[y + j] == t[j] by {
        super::btrun::lemma_at(is, y, t, j);
    }
    assert(B_FLOOR < sh.bw);
    assert(lok(is, fs, sh, y)) by {
        assert(fs[y + 1] == ft[1]);
    }
    assert(lok(is, fs, sh, y + 1)) by {
        assert(fs[y + 2] == ft[2]);
    }
    assert(lok(is, fs, sh, y + 2)) by {
        assert(fs[y + 3] == ft[3]);
    }
    assert(lok(is, fs, sh, y + 3)) by {
        assert(fs[y + 4] == ft[4]);
    }
    assert(lok(is, fs, sh, y + 4)) by {
        assert(fs[y + 5] == ft[5]);
    }
    assert(lok(is, fs, sh, y + 5)) by {
        assert(fs[y + 6] == ft[6]);
    }
    assert(lok(is, fs, sh, y + 6)) by {
        assert(fs[y + 7] == ft[7]);
    }
    assert(lok(is, fs, sh, y + 7));
    assert forall|x: int| y <= x < y + 8 implies #[trigger] lok(is, fs, sh, x) by {
        assert(lok(is, fs, sh, y + (x - y)));
    }
}

/// `btsim::gmove_insns` at `p1` from [`rs`] is certified from [`sgm_f`],
/// [`rs`] past it.
proof fn lemma_sgm_cert(is: Seq<Insn>, fs: Seq<Facts>, sh: Shape, l: BtLay, p1: int)
    requires
        lctx(is, fs, sh, l),
        8 <= p1,
        at_code(is, p1, gmove_insns(p1)),
        at_f(fs, p1, sgm_f()),
        p1 + 5 < is.len(),
        fs[p1 + 5] == rs(),
    ensures
        forall|x: int| p1 <= x < p1 + 5 ==> #[trigger] lok(is, fs, sh, x),
{
    let t = gmove_insns(p1);
    let ft = sgm_f();
    lemma_br(p1 + 4, bail_pc());
    assert forall|j: int| 0 <= j < 5 implies fs[p1 + j] == #[trigger] ft[j] && is[p1 + j] == t[j] by {
        super::btrun::lemma_at(is, p1, t, j);
    }
    assert(lok(is, fs, sh, p1)) by {
        assert(fs[p1 + 1] == ft[1]);
    }
    assert(lok(is, fs, sh, p1 + 1)) by {
        assert(fs[p1 + 2] == ft[2]);
    }
    assert(lok(is, fs, sh, p1 + 2)) by {
        assert(fs[p1 + 3] == ft[3]);
    }
    assert(lok(is, fs, sh, p1 + 3)) by {
        assert(fs[p1 + 4] == ft[4]);
    }
    assert(lok(is, fs, sh, p1 + 4));
    assert forall|x: int| p1 <= x < p1 + 5 implies #[trigger] lok(is, fs, sh, x) by {
        assert(lok(is, fs, sh, p1 + (x - p1)));
    }
}

/// [`sstart_tail`] at `p3` from [`rs`] is certified from [`stail_f`], on
/// to `next` with [`hd`].
proof fn lemma_stail_cert(is: Seq<Insn>, fs: Seq<Facts>, sh: Shape, l: BtLay, p3: int, next: int)
    requires
        lctx(is, fs, sh, l),
        8 <= p3,
        at_code(is, p3, sstart_tail(p3, next)),
        at_f(fs, p3, stail_f()),
        p3 + 7 <= next < is.len(),
        fs[next] == hd(),
    ensures
        forall|x: int| p3 <= x < p3 + 7 ==> #[trigger] lok(is, fs, sh, x),
{
    let t = sstart_tail(p3, next);
    let ft = stail_f();
    lemma_br(p3 + 2, bail_pc());
    lemma_br(p3 + 5, bail_pc());
    assert forall|j: int| 0 <= j < 7 implies fs[p3 + j] == #[trigger] ft[j] && is[p3 + j] == t[j] by {
        super::btrun::lemma_at(is, p3, t, j);
    }
    assert(lok(is, fs, sh, p3)) by {
        assert(fs[p3 + 1] == ft[1]);
    }
    assert(lok(is, fs, sh, p3 + 1)) by {
        assert(fs[p3 + 2] == ft[2]);
    }
    assert(lok(is, fs, sh, p3 + 2)) by {
        assert(fs[p3 + 3] == ft[3]);
    }
    assert(lok(is, fs, sh, p3 + 3)) by {
        assert(fs[p3 + 4] == ft[4]);
    }
    assert(lok(is, fs, sh, p3 + 4)) by {
        assert(fs[p3 + 5] == ft[5]);
    }
    assert(lok(is, fs, sh, p3 + 5)) by {
        assert(fs[p3 + 6] == ft[6]);
    }
    super::btcert::lemma_b_hd(is, fs, sh, l, p3 + 6, next, rs());
    assert forall|x: int| p3 <= x < p3 + 7 implies #[trigger] lok(is, fs, sh, x) by {
        assert(lok(is, fs, sh, p3 + (x - p3)));
    }
}

/// A scan_substring's start at `q` ([`sstart_insns`]) is certified from
/// [`sstart_f`] (JS1, JS2): before the backtrack routine (the group
/// tests' "no" branch), its mark's site a site, the restore site below
/// 0x100, each group's slots in the block, the next head after it.
#[verifier::spinoff_prover]
pub(crate) proof fn lemma_sstart_cert(is: Seq<Insn>, fs: Seq<Facts>, sh: Shape, l: BtLay, p: Program<u8>, k: int, q: int)
    requires
        lctx(is, fs, sh, l),
        8 <= q,
        at_code(is, q, sstart_insns(p, l, k, q)),
        at_f(fs, q, sstart_f(l, scs_groups(p, k).len() as int)),
        1 <= scs_groups(p, k).len(),
        q + sstart_len(l, scs_groups(p, k).len() as int) <= l.back,
        q + sstart_len(l, scs_groups(p, k).len() as int) <= l.heads[k + 1] < is.len(),
        fs[l.heads[k + 1]] == hd(),
        0 <= l.site[k] < 0x100,
        2 <= l.c0 <= 0x101,
        forall|j: int| 0 <= j < scs_groups(p, k).len() ==> V0 + 2 * (#[trigger] scs_groups(p, k)[j]) + 1 < sh.bw,
    ensures
        forall|x: int| q <= x < q + sstart_len(l, scs_groups(p, k).len() as int) ==> #[trigger] lok(is, fs, sh, x),
{
    let gs = scs_groups(p, k);
    let m = gs.len() as int;
    let y = q + 2 + 6 * m;
    let p1 = y + 8 + push_len(l);
    let p2 = p1 + 5;
    let p3 = p2 + 2 + push_len(l);
    let next = l.heads[k + 1];
    let ch = chg_insns(q, 2);
    let cl = clist_insns(q + 2, gs, 0, y, l.back);
    let md = sstart_mid(y);
    let ps = push_insns(y + 8, l.site[k], l);
    let gm = gmove_insns(p1);
    let c2 = chg_insns(p2, 1);
    let rp = rpush_insns(p2 + 2, rsite(l), l);
    let tl = sstart_tail(p3, next);
    lemma_clist_len(q + 2, gs, 0, y, l.back);
    super::btrun::lemma_snap_len(0, nv(l));
    lemma_rpush_len(p2 + 2, rsite(l), l);
    assert(ps.len() == push_len(l));
    lemma_sstart_code_at(is, p, l, k, q);
    let fcl = super::btcert::same(6 * m, bd());
    let fps = push_f(l, bd());
    let fc2 = chg_f(1, rs());
    lemma_sstart_f_at(fs, l, q, m);
    // The charge and the group tests.
    assert(fs[y] == bd()) by {
        assert(fs[y + 0] == smid_f()[0]);
    }
    assert(fs[q + 2] == bd()) by {
        assert(fs[q + 2 + 0] == fcl[0]);
    }
    lemma_chg_bd(is, fs, sh, l, q, 2);
    super::btcert::lemma_same(fs, q + 2, 6 * m, bd());
    super::btcert::lemma_clist_cert(is, fs, sh, l, q + 2, gs, 0, y, l.back);
    // The bounds and the mark's push.
    assert(fs[y + 8] == bd()) by {
        assert(fs[y + 8 + 0] == fps[0]);
    }
    lemma_smid_cert(is, fs, sh, l, y);
    assert(fs[p1] == rs()) by {
        assert(fs[p1 + 0] == sgm_f()[0]);
    }
    super::btcert::lemma_push(is, fs, sh, l, y + 8, l.site[k], bd());
    // The move, the charge and the restore frame's push.
    assert(fs[p2] == rs()) by {
        assert(fs[p2 + 0] == fc2[0]);
    }
    lemma_sgm_cert(is, fs, sh, l, p1);
    assert(fs[p2 + 2] == bd()) by {
        assert(fs[p2 + 2 + 0] == fps[0]);
    }
    super::btcert::lemma_chg(is, fs, sh, l, p2, 1, rs());
    assert(fs[p3] == rs()) by {
        assert(fs[p3 + 0] == stail_f()[0]);
    }
    lemma_rpush_cert(is, fs, sh, l, p2 + 2, rsite(l), bd());
    // The end lowered.
    lemma_stail_cert(is, fs, sh, l, p3, next);
    assert forall|x: int| q <= x < q + sstart_len(l, m) implies #[trigger] lok(is, fs, sh, x) by {
        if x < q + 2 {
            assert(x == q || x == q + 1);
        }
    }
}

/// [`send_mid`]'s first half's facts (its words 0 to 15) from
/// `btcert::gf` (the scan's, at a mark): the site checks; the charge;
/// the first guarded move up (`ad`, then `room`); the second charge from
/// [`rs`] and the second move up from [`bd`].
pub(crate) open spec fn emid_f1() -> Seq<Facts> {
    let c = Facts { ch: true, ..gf() };
    let a = Facts { ad: true, ch: true, ..rs() };
    let b = Facts { ad: true, ..bd() };
    seq![
        gf(),
        gf(),
        gf(),
        gf(),
        gf(),
        Facts { s8: true, ..gf() },
        c,
        a,
        Facts { f167: true, ..a },
        Facts { room: true, ..a },
        rs(),
        Facts { s8: true, ..rs() },
        bd(),
        b,
        Facts { f167: true, ..b },
        Facts { room: true, ..b },
    ]
}

/// [`send_mid`]'s second half's facts (its words 16 to 30) from [`rs`]:
/// the pop guard down to the restore frame (`sd`, `f164`, then `pop` and
/// `fx`), its loads, the pops back to the mark (each leaving `gf`), the
/// mark's position (the bound on it dropped, `btcheck::back2`).
pub(crate) open spec fn emid_f2() -> Seq<Facts> {
    let s = Facts { sd: true, ..rs() };
    let pp = Facts { sd: true, pop: true, fx: true, ..rs() };
    seq![
        rs(),
        s,
        Facts { f164: true, ..s },
        pp,
        pp,
        pp,
        pp,
        pp,
        pp,
        gf(),
        s,
        Facts { f164: true, ..s },
        pp,
        gf(),
        Facts { le: false, ..gf() },
    ]
}

/// [`send_back`]'s facts, from `gf` without the position's bound: the
/// top guard's ([`send_top`]: x11 a scratch word, none of its facts
/// held), then [`eput_f`].
pub(crate) open spec fn eback_f() -> Seq<Facts> {
    let g = Facts { le: false, ..gf() };
    seq![g, g] + eput_f()
}

/// [`send_put`]'s facts: the compare with x12 (`f11`, under
/// `Shape::x12`), `e11` past its guard, the move into x1, the position's
/// compare and its guard.
pub(crate) open spec fn eput_f() -> Seq<Facts> {
    let g = Facts { le: false, ..gf() };
    seq![g, g, Facts { f11: true, ..g }, Facts { e11: true, ..g }, g, Facts { fc: true, fx2: true, ..g }]
}

/// [`send_insns`]' facts.
pub(crate) open spec fn send_f(l: BtLay) -> Seq<Facts> {
    chg_f(1, hd()) + push_f(l, bd()) + super::btnapl::scan_n_f() + emid_f1() + emid_f2() + eback_f()
        + super::btreccert::rloop_f() + chg_f(1, hd()) + push_f(l, bd()) + seq![rs()]
}

/// [`send_mid`]'s words 0 to 15 at `r + 18` are certified from
/// [`emid_f1`], [`rs`] past them.
#[verifier::spinoff_prover]
proof fn lemma_emid1_cert(is: Seq<Insn>, fs: Seq<Facts>, sh: Shape, l: BtLay, r: int, ms: int)
    requires
        lctx(is, fs, sh, l),
        8 <= r,
        0 <= l.l0 < 0x100,
        0 <= ms < 0x100,
        at_code(is, r + 18, send_mid(r, l, ms)),
        at_f(fs, r + 18, emid_f1()),
        r + 49 < is.len(),
        fs[r + 1] == hd(),
        fs[r + 34] == rs(),
    ensures
        forall|x: int| r + 18 <= x < r + 34 ==> #[trigger] lok(is, fs, sh, x),
{
    let t = send_mid(r, l, ms);
    let ft = emid_f1();
    let b = r + 18;
    lemma_br(r + 19, r + 1);
    lemma_br(r + 21, bail_pc());
    lemma_br(r + 23, bail_pc());
    lemma_br(r + 26, bail_pc());
    lemma_br(r + 29, bail_pc());
    lemma_br(r + 32, bail_pc());
    assert(super::btcheck::fsb(sh) == fsb_l(l));
    assert forall|j: int| 0 <= j < 16 implies fs[b + j] == #[trigger] ft[j] && is[b + j] == t[j] by {
        super::btrun::lemma_at(is, b, t, j);
    }
    assert(lok(is, fs, sh, b)) by {
        assert(fs[b + 1] == ft[1]);
    }
    assert(lok(is, fs, sh, b + 1)) by {
        assert(fs[b + 2] == ft[2]);
    }
    assert(lok(is, fs, sh, b + 2)) by {
        assert(fs[b + 3] == ft[3]);
    }
    assert(lok(is, fs, sh, b + 3)) by {
        assert(fs[b + 4] == ft[4]);
    }
    assert(lok(is, fs, sh, b + 4)) by {
        assert(fs[b + 5] == ft[5]);
    }
    assert(lok(is, fs, sh, b + 5)) by {
        assert(fs[b + 6] == ft[6]);
    }
    assert(lok(is, fs, sh, b + 6)) by {
        assert(fs[b + 7] == ft[7]);
    }
    assert(lok(is, fs, sh, b + 7)) by {
        assert(fs[b + 8] == ft[8]);
    }
    assert(lok(is, fs, sh, b + 8)) by {
        assert(fs[b + 9] == ft[9]);
    }
    assert(lok(is, fs, sh, b + 9)) by {
        assert(fs[b + 10] == ft[10]);
    }
    assert(lok(is, fs, sh, b + 10)) by {
        assert(fs[b + 11] == ft[11]);
    }
    assert(lok(is, fs, sh, b + 11)) by {
        assert(fs[b + 12] == ft[12]);
    }
    assert(lok(is, fs, sh, b + 12)) by {
        assert(fs[b + 13] == ft[13]);
    }
    assert(lok(is, fs, sh, b + 13)) by {
        assert(fs[b + 14] == ft[14]);
    }
    assert(lok(is, fs, sh, b + 14)) by {
        assert(fs[b + 15] == ft[15]);
    }
    assert(lok(is, fs, sh, b + 15));
    assert forall|x: int| r + 18 <= x < r + 34 implies #[trigger] lok(is, fs, sh, x) by {
        assert(lok(is, fs, sh, b + (x - b)));
    }
}

/// [`send_mid`]'s words 16 to 30 at `r + 34` are certified from
/// [`emid_f2`], given the facts past them.
#[verifier::spinoff_prover]
proof fn lemma_emid2_cert(is: Seq<Insn>, fs: Seq<Facts>, sh: Shape, l: BtLay, r: int, ms: int)
    requires
        lctx(is, fs, sh, l),
        8 <= r,
        2 <= l.c0 <= 0x101,
        at_code(is, r + 18, send_mid(r, l, ms)),
        at_f(fs, r + 34, emid_f2()),
        r + 49 < is.len(),
        fs[r + 49] == (Facts { le: false, ..gf() }),
        B_ZERO < sh.bw,
    ensures
        forall|x: int| r + 34 <= x < r + 49 ==> #[trigger] lok(is, fs, sh, x),
{
    let t = send_mid(r, l, ms);
    let ft = emid_f2();
    let b = r + 34;
    lemma_br(r + 36, bail_pc());
    lemma_br(r + 39, bail_pc());
    lemma_br(r + 45, bail_pc());
    assert(super::btcheck::fsb(sh) == fsb_l(l));
    assert forall|j: int| 0 <= j < 15 implies fs[b + j] == #[trigger] ft[j] && is[b + j] == t[16 + j] by {
        super::btrun::lemma_at(is, r + 18, t, 16 + j);
    }
    assert(lok(is, fs, sh, b)) by {
        assert(fs[b + 1] == ft[1]);
    }
    assert(lok(is, fs, sh, b + 1)) by {
        assert(fs[b + 2] == ft[2]);
    }
    assert(lok(is, fs, sh, b + 2)) by {
        assert(fs[b + 3] == ft[3]);
    }
    assert(lok(is, fs, sh, b + 3)) by {
        assert(fs[b + 4] == ft[4]);
    }
    assert(lok(is, fs, sh, b + 4)) by {
        assert(fs[b + 5] == ft[5]);
    }
    assert(lok(is, fs, sh, b + 5)) by {
        assert(fs[b + 6] == ft[6]);
    }
    assert(lok(is, fs, sh, b + 6)) by {
        assert(fs[b + 7] == ft[7]);
    }
    assert(lok(is, fs, sh, b + 7)) by {
        assert(fs[b + 8] == ft[8]);
    }
    assert(lok(is, fs, sh, b + 8)) by {
        assert(fs[b + 9] == ft[9]);
    }
    assert(lok(is, fs, sh, b + 9)) by {
        assert(fs[b + 10] == ft[10]);
    }
    assert(lok(is, fs, sh, b + 10)) by {
        assert(fs[b + 11] == ft[11]);
    }
    assert(lok(is, fs, sh, b + 11)) by {
        assert(fs[b + 12] == ft[12]);
    }
    assert(lok(is, fs, sh, b + 12)) by {
        assert(fs[b + 13] == ft[13]);
    }
    assert(lok(is, fs, sh, b + 13)) by {
        assert(fs[b + 14] == ft[14]);
    }
    assert(lok(is, fs, sh, b + 14));
    assert forall|x: int| r + 34 <= x < r + 49 implies #[trigger] lok(is, fs, sh, x) by {
        assert(lok(is, fs, sh, b + (x - b)));
    }
}

/// [`send_back`] at `t` is certified from [`eback_f`] in a layout with
/// x12 the whole length (`Shape::x12`), [`hd`] past it.
proof fn lemma_eback_cert(is: Seq<Insn>, fs: Seq<Facts>, sh: Shape, l: BtLay, t: int)
    requires
        lctx(is, fs, sh, l),
        sh.x12,
        8 <= t,
        at_code(is, t, send_back(t)),
        at_f(fs, t, eback_f()),
        t + 8 < is.len(),
        fs[t + 8] == hd(),
    ensures
        forall|x: int| t <= x < t + 8 ==> #[trigger] lok(is, fs, sh, x),
{
    let g = Facts { le: false, ..gf() };
    let top = send_top(t);
    let gg = seq![g, g];
    reveal(send_back);
    assert(send_back(t) == top + send_put(t + 2));
    assert(eback_f() == gg + eput_f());
    lemma_at_code_split(is, t, top, send_put(t + 2));
    super::btcert::lemma_at_f_split(fs, t, gg, eput_f());
    lemma_br(t + 1, bail_pc());
    super::btrun::lemma_at(is, t, top, 0);
    super::btrun::lemma_at(is, t, top, 1);
    assert(fs[t + 0] == gg[0] && fs[t + 1] == gg[1]);
    assert(fs[t + 2] == g) by {
        assert(fs[t + 2 + 0] == eput_f()[0]);
    }
    assert(lok(is, fs, sh, t));
    assert(lok(is, fs, sh, t + 1));
    lemma_eput_cert(is, fs, sh, l, t + 2);
    assert forall|x: int| t <= x < t + 8 implies #[trigger] lok(is, fs, sh, x) by {
        if x < t + 2 {
            assert(x == t || x == t + 1);
        }
    }
}

/// [`send_put`] at `t` is certified from [`eput_f`] in a layout with x12
/// the whole length (`Shape::x12`), [`hd`] past it.
proof fn lemma_eput_cert(is: Seq<Insn>, fs: Seq<Facts>, sh: Shape, l: BtLay, t: int)
    requires
        lctx(is, fs, sh, l),
        sh.x12,
        8 <= t,
        at_code(is, t, send_put(t)),
        at_f(fs, t, eput_f()),
        t + 6 < is.len(),
        fs[t + 6] == hd(),
    ensures
        forall|x: int| t <= x < t + 6 ==> #[trigger] lok(is, fs, sh, x),
{
    let c = send_put(t);
    let ft = eput_f();
    lemma_br(t + 2, bail_pc());
    lemma_br(t + 5, bail_pc());
    assert forall|j: int| 0 <= j < 6 implies fs[t + j] == #[trigger] ft[j] && is[t + j] == c[j] by {
        super::btrun::lemma_at(is, t, c, j);
    }
    assert(lok(is, fs, sh, t)) by {
        assert(fs[t + 1] == ft[1]);
    }
    assert(lok(is, fs, sh, t + 1)) by {
        assert(fs[t + 2] == ft[2]);
    }
    assert(lok(is, fs, sh, t + 2)) by {
        assert(fs[t + 3] == ft[3]);
    }
    assert(lok(is, fs, sh, t + 3)) by {
        assert(fs[t + 4] == ft[4]);
    }
    assert(lok(is, fs, sh, t + 4)) by {
        assert(fs[t + 5] == ft[5]);
    }
    assert(lok(is, fs, sh, t + 5));
    assert forall|x: int| t <= x < t + 6 implies #[trigger] lok(is, fs, sh, x) by {
        assert(lok(is, fs, sh, t + (x - t)));
    }
}

/// A scan_substring's end at `q` ([`send_insns`]) is certified from
/// [`send_f`] (JS1, JS2) in a layout with x12 the whole length
/// (`Shape::x12`): its lookaround's site, `l0`, the restore and closed
/// sites below 0x100, the next head after it.
#[verifier::spinoff_prover]
pub(crate) proof fn lemma_send_cert(is: Seq<Insn>, fs: Seq<Facts>, sh: Shape, l: BtLay, q: int, ms: int, next: int)
    requires
        lctx(is, fs, sh, l),
        sh.x12,
        8 <= q,
        q + send_len(l) <= next < is.len(),
        fs[next] == hd(),
        2 <= l.c0 <= 0x100,
        0 <= l.l0 < 0x100,
        0 <= ms < 0x100,
        at_code(is, q, send_insns(q, l, ms, next)),
        at_f(fs, q, send_f(l)),
        B_ZERO < sh.bw,
    ensures
        forall|x: int| q <= x < q + send_len(l) ==> #[trigger] lok(is, fs, sh, x),
{
    // Its two halves, from the charge to the scanned end's back and from
    // the repush loop to the branch, on provers of their own (rlimit
    // headroom, #2321).
    let a = q + 59 + push_len(l);
    let lo = send_lo(q, l, ms);
    let hi = send_hi(a, l, next);
    let flo = send_lo_f(l);
    let fhi = send_hi_f(l);
    lemma_send_halves(q, l, ms, next);
    lemma_at_code_split(is, q, lo, hi);
    super::btcert::lemma_at_f_split(fs, q, flo, fhi);
    assert(fs[a] == hd()) by {
        assert(fs[a + 0] == fhi[0]);
    }
    lemma_send_lo_cert(is, fs, sh, l, q, ms);
    lemma_send_hi_cert(is, fs, sh, l, a, next);
}

/// [`send_insns`] is [`send_lo`] then [`send_hi`], [`send_f`] their
/// facts, the first `59 + push_len(l)` long.
#[verifier::spinoff_prover]
proof fn lemma_send_halves(q: int, l: BtLay, ms: int, next: int)
    requires
        0 <= nv(l),
    ensures
        send_insns(q, l, ms, next) == send_lo(q, l, ms) + send_hi(q + 59 + push_len(l), l, next),
        send_lo(q, l, ms).len() == 59 + push_len(l),
        send_f(l) == send_lo_f(l) + send_hi_f(l),
        send_lo_f(l).len() == 59 + push_len(l),
        send_hi_f(l)[0] == hd(),
{
    reveal(send_insns);
    let r = q + 2 + push_len(l);
    lemma_rpush_len(q + 2, rsite(l), l);
    lemma_send_back_len(r + 49);
    super::btnapl::lemma_scan_n_len(r, l);
    super::btrun::lemma_snap_len(0, nv(l));
    assert(send_insns(q, l, ms, next) =~= send_lo(q, l, ms) + send_hi(q + 59 + push_len(l), l, next));
    assert(push_f(l, bd()).len() == push_len(l));
    assert(send_f(l) =~= send_lo_f(l) + send_hi_f(l));
}

/// [`send_insns`]' words up to its repush loop: the charge, the restore
/// frame's push, the scan, [`send_mid`] and [`send_back`].
pub(crate) open spec fn send_lo(q: int, l: BtLay, ms: int) -> Seq<Insn> {
    let r = q + 2 + push_len(l);
    chg_insns(q, 1) + rpush_insns(q + 2, rsite(l), l) + super::btnapl::scan_n_insns(r, l) + send_mid(r, l, ms)
        + send_back(r + 49)
}

/// [`send_insns`]' words from its repush loop at `a`: the loop, the
/// charge, the closed frame's push and the branch to `next`.
pub(crate) open spec fn send_hi(a: int, l: BtLay, next: int) -> Seq<Insn> {
    let d = a + 10;
    repush_loop(a, l, d) + chg_insns(d, 1) + push_insns(d + 2, super::btnapl::csite(l), l) + seq![
        b_to(d + 2 + push_len(l), next),
    ]
}

/// [`send_lo`]'s facts.
pub(crate) open spec fn send_lo_f(l: BtLay) -> Seq<Facts> {
    chg_f(1, hd()) + push_f(l, bd()) + super::btnapl::scan_n_f() + emid_f1() + emid_f2() + eback_f()
}

/// [`send_hi`]'s facts.
pub(crate) open spec fn send_hi_f(l: BtLay) -> Seq<Facts> {
    super::btreccert::rloop_f() + chg_f(1, hd()) + push_f(l, bd()) + seq![rs()]
}

/// [`send_lo`] at `q` is certified from [`send_lo_f`], [`hd`] past it.
#[verifier::spinoff_prover]
proof fn lemma_send_lo_cert(is: Seq<Insn>, fs: Seq<Facts>, sh: Shape, l: BtLay, q: int, ms: int)
    requires
        lctx(is, fs, sh, l),
        sh.x12,
        8 <= q,
        q + 59 + push_len(l) < is.len(),
        fs[q + 59 + push_len(l)] == hd(),
        2 <= l.c0 <= 0x100,
        0 <= l.l0 < 0x100,
        0 <= ms < 0x100,
        at_code(is, q, send_lo(q, l, ms)),
        at_f(fs, q, send_lo_f(l)),
        B_ZERO < sh.bw,
    ensures
        forall|x: int| q <= x < q + 59 + push_len(l) ==> #[trigger] lok(is, fs, sh, x),
{
    let r = q + 2 + push_len(l);
    let c1 = chg_insns(q, 1);
    let rp = rpush_insns(q + 2, rsite(l), l);
    let sc = super::btnapl::scan_n_insns(r, l);
    let md = send_mid(r, l, ms);
    let bk = send_back(r + 49);
    lemma_rpush_len(q + 2, rsite(l), l);
    lemma_send_back_len(r + 49);
    super::btnapl::lemma_scan_n_len(r, l);
    lemma_at_code_split(is, q, c1 + rp + sc + md, bk);
    lemma_at_code_split(is, q, c1 + rp + sc, md);
    lemma_at_code_split(is, q, c1 + rp, sc);
    lemma_at_code_split(is, q, c1, rp);
    let f1 = chg_f(1, hd());
    let fp = push_f(l, bd());
    let fsc = super::btnapl::scan_n_f();
    assert(fp.len() == push_len(l));
    super::btcert::lemma_at_f_split(fs, q, f1 + fp + fsc + emid_f1() + emid_f2(), eback_f());
    super::btcert::lemma_at_f_split(fs, q, f1 + fp + fsc + emid_f1(), emid_f2());
    super::btcert::lemma_at_f_split(fs, q, f1 + fp + fsc, emid_f1());
    super::btcert::lemma_at_f_split(fs, q, f1 + fp, fsc);
    super::btcert::lemma_at_f_split(fs, q, f1, fp);
    // The charge and the scanned end's restore frame.
    assert(fs[q + 2] == bd()) by {
        assert(fs[q + 2 + 0] == fp[0]);
    }
    super::btcert::lemma_chg(is, fs, sh, l, q, 1, hd());
    assert(fs[r] == hd()) by {
        assert(fs[r + 0] == fsc[0]);
    }
    lemma_rpush_cert(is, fs, sh, l, q + 2, rsite(l), bd());
    // The scan.
    assert(fs[r + 18] == gf()) by {
        assert(fs[r + 18 + 0] == emid_f1()[0]);
    }
    super::btnapl::lemma_scan_n_cert(is, fs, sh, l, r);
    assert(fs[r + 1] == hd()) by {
        assert(fs[r + 1] == fsc[1]);
    }
    // The restore frame read, the mark's position, the outer end back.
    assert(fs[r + 34] == rs()) by {
        assert(fs[r + 34 + 0] == emid_f2()[0]);
    }
    lemma_emid1_cert(is, fs, sh, l, r, ms);
    assert(fs[r + 49] == (Facts { le: false, ..gf() })) by {
        assert(fs[r + 49 + 0] == eback_f()[0]);
    }
    lemma_emid2_cert(is, fs, sh, l, r, ms);
    lemma_eback_cert(is, fs, sh, l, r + 49);
    assert forall|x: int| q <= x < q + 59 + push_len(l) implies #[trigger] lok(is, fs, sh, x) by {
        if x < q + 2 {
            assert(x == q || x == q + 1);
        }
    }
}

/// [`send_hi`] at `a` is certified from [`send_hi_f`], [`hd`] at `next`.
#[verifier::spinoff_prover]
proof fn lemma_send_hi_cert(is: Seq<Insn>, fs: Seq<Facts>, sh: Shape, l: BtLay, a: int, next: int)
    requires
        lctx(is, fs, sh, l),
        8 <= a,
        a + 13 + push_len(l) <= next < is.len(),
        fs[next] == hd(),
        2 <= l.c0 <= 0x100,
        at_code(is, a, send_hi(a, l, next)),
        at_f(fs, a, send_hi_f(l)),
    ensures
        forall|x: int| a <= x < a + 13 + push_len(l) ==> #[trigger] lok(is, fs, sh, x),
{
    let d = a + 10;
    let g = d + 2 + push_len(l);
    let rl = repush_loop(a, l, d);
    let ch = chg_insns(d, 1);
    let ps = push_insns(d + 2, super::btnapl::csite(l), l);
    let tl = seq![b_to(g, next)];
    super::btrun::lemma_snap_len(0, nv(l));
    assert(ps.len() == push_len(l));
    lemma_at_code_split(is, a, rl + ch + ps, tl);
    lemma_at_code_split(is, a, rl + ch, ps);
    lemma_at_code_split(is, a, rl, ch);
    let f1 = chg_f(1, hd());
    let fp = push_f(l, bd());
    let frl = super::btreccert::rloop_f();
    assert(fp.len() == push_len(l));
    super::btcert::lemma_at_f_split(fs, a, frl + f1 + fp, seq![rs()]);
    super::btcert::lemma_at_f_split(fs, a, frl + f1, fp);
    super::btcert::lemma_at_f_split(fs, a, frl, f1);
    // The repush loop, the charge, the closed frame's push and the branch.
    assert(fs[d] == hd()) by {
        assert(fs[d + 0] == f1[0]);
    }
    super::btreccert::lemma_rloop_cert(is, fs, sh, l, a, d);
    assert(fs[d + 2] == bd()) by {
        assert(fs[d + 2 + 0] == fp[0]);
    }
    super::btcert::lemma_chg(is, fs, sh, l, d, 1, hd());
    assert(fs[g] == rs()) by {
        assert(fs[g + 0] == seq![rs()][0]);
    }
    super::btcert::lemma_push(is, fs, sh, l, d + 2, super::btnapl::csite(l), bd());
    super::btrun::lemma_at(is, g, tl, 0);
    super::btcert::lemma_b_hd(is, fs, sh, l, g, next, rs());
}

// ---- The entry stub ----

/// [`x12_stub_insns`]' words.
pub(crate) open spec fn x12_stub_len() -> int {
    7
}

/// The entry stub of a layout with a scan_substring at `q` (main's QB
/// (c), 2026-11-29): the whole length into x12 (`mov x12, x1`, while x1
/// is still the whole length), the match calls and the heap bytes loaded
/// (as `btsim::stub_insns` does for a skip), a call charged (the stub
/// lies past the backtrack routine, so its branch to the first template
/// goes back, which the certificate takes only past a charge; the first
/// attempt pays one call more than the VM's, which a bail at the limit
/// hands to the VM, JS8), `cmp x2, x1` (the first template's facts), and
/// on to `to` (the first template, or with a skip the next start's
/// skip).
#[verifier::opaque]
pub(crate) open spec fn x12_stub_insns(q: int, to: int) -> Seq<Insn> {
    seq![Insn::Mov { d: 12, s: 1 }, Insn::LdrBlk { t: 8, k: 0 }, Insn::LdrBlk { t: 13, k: 1 }] + chg_insns(q + 3, 1)
        + seq![Insn::CmpX2X1, b_to(q + 6, to)]
}

/// [`x12_stub_insns`]' words.
pub(crate) proof fn lemma_x12_stub_len(q: int, to: int)
    ensures
        x12_stub_insns(q, to).len() == x12_stub_len(),
{
    reveal(x12_stub_insns);
}

/// [`x12_stub_insns`]' facts: the entry's at the copy; x12 the whole
/// length at the calls' load (`btcheck::x12_ok`'s `w12`); then
/// `btcert::hd`, the charge's from it, `btcert::bd` at the compare, and
/// the compare's flags at the branch.
pub(crate) open spec fn x12_stub_f() -> Seq<Facts> {
    seq![super::btcheck::entry_facts(), Facts { w12: true, ..super::btcheck::entry_facts() }, hd()] + chg_f(1, hd())
        + seq![bd(), Facts { fc: true, fx2: true, ..bd() }]
}

/// The entry stub at `q` ([`x12_stub_insns`]) is certified from
/// [`x12_stub_f`], given `btcert::hd` at its target, and keeps
/// `btcheck::x12_ok`'s edges: its copy keeps the calls unloaded, its load
/// has x12 the whole length.
#[verifier::spinoff_prover]
pub(crate) proof fn lemma_x12_stub_cert(is: Seq<Insn>, fs: Seq<Facts>, sh: Shape, l: BtLay, q: int, to: int)
    requires
        lctx(is, fs, sh, l),
        8 <= q,
        at_code(is, q, x12_stub_insns(q, to)),
        at_f(fs, q, x12_stub_f()),
        q + x12_stub_len() <= is.len(),
        0 <= to < is.len(),
        fs[to] == hd(),
    ensures
        forall|x: int| q <= x < q + x12_stub_len() ==> #[trigger] lok(is, fs, sh, x),
        forall|x: int| q <= x < q + x12_stub_len() ==> #[trigger] super::btcheck::x12_edge(is, fs, sh, x),
{
    reveal(x12_stub_insns);
    let t = x12_stub_insns(q, to);
    let ft = x12_stub_f();
    let h = seq![Insn::Mov { d: 12, s: 1 }, Insn::LdrBlk { t: 8, k: 0 }, Insn::LdrBlk { t: 13, k: 1 }];
    let c = chg_insns(q + 3, 1);
    let tl = seq![Insn::CmpX2X1, b_to(q + 6, to)];
    assert(t == h + c + tl);
    lemma_at_code_split(is, q, h + c, tl);
    lemma_at_code_split(is, q, h, c);
    let fh = seq![super::btcheck::entry_facts(), Facts { w12: true, ..super::btcheck::entry_facts() }, hd()];
    let fc = chg_f(1, hd());
    let fl = seq![bd(), Facts { fc: true, fx2: true, ..bd() }];
    assert(ft == fh + fc + fl);
    super::btcert::lemma_at_f_split(fs, q, fh + fc, fl);
    super::btcert::lemma_at_f_split(fs, q, fh, fc);
    assert forall|j: int| 0 <= j < 3 implies is[q + j] == h[j] && fs[q + j] == fh[j] by {
        super::btrun::lemma_at(is, q, h, j);
    }
    assert(fs[q + 3] == hd()) by {
        assert(fs[q + 3 + 0] == fc[0]);
    }
    assert(fs[q + 5] == bd()) by {
        assert(fs[q + 5 + 0] == fl[0]);
    }
    assert(fs[q + 6] == fl[1]);
    super::btcert::lemma_chg(is, fs, sh, l, q + 3, 1, hd());
    super::btrun::lemma_at(is, q + 5, tl, 0);
    super::btrun::lemma_at(is, q + 5, tl, 1);
    lemma_br(q + 6, to);
    lemma_br(q + 4, bail_pc());
    assert(lok(is, fs, sh, q));
    assert(lok(is, fs, sh, q + 1));
    assert(lok(is, fs, sh, q + 2));
    assert(lok(is, fs, sh, q + 5));
    assert(lok(is, fs, sh, q + 6));
    assert(is[q + 3] == c[0] && is[q + 4] == c[1]) by {
        super::btrun::lemma_at(is, q + 3, c, 0);
        super::btrun::lemma_at(is, q + 3, c, 1);
    }
    assert(fs[q + 4] == fc[1]);
    assert forall|x: int| q <= x < q + x12_stub_len() implies #[trigger] super::btcheck::x12_edge(is, fs, sh, x) by {
        if x == q + 3 || x == q + 4 {
        }
    }
}

/// `btsim::stub_insns` has `btsim::stub_len` words, whichever its case.
pub(crate) proof fn lemma_stub_len(q: int, l: BtLay)
    ensures
        super::btsim::stub_insns(q, l).len() == super::btsim::stub_len(l),
{
    lemma_x12_stub_len(q, super::btsim::stub_to(l));
}

/// Where the backtrack routine goes with no frame left
/// (`btsim::back_nx`) has [`hd`]: the next start's first facts, or the
/// guard's ([`scs_guard_f`]) for a layout that narrows the view.
#[verifier::spinoff_prover]
pub(crate) proof fn lemma_back_nx_hd(fs: Seq<Facts>, l: BtLay)
    requires
        at_f(fs, super::btsim::stub_pc(l), super::btcert::stub_f(l)),
        fs[super::btsim::next_pc(l)] == hd(),
    ensures
        fs[super::btsim::back_nx(l)] == hd(),
{
    if l.scs {
        let sp = super::btsim::stub_pc(l);
        let s = x12_stub_f() + scs_guard_f();
        assert(super::btcert::stub_f(l) == s);
        assert(s.len() == x12_stub_len() + 2);
        assert(fs[sp + x12_stub_len()] == s[x12_stub_len()]);
    }
}

/// The next start's guard at `q` (main's Q5 (a)), where the backtrack
/// routine of a layout that narrows the view goes with no frame left
/// (`btsim::back_nx`): `cmp x12, x1; b.ne` to the bail exit, so that an
/// empty stack at a narrowed view (x1 below x12, the whole length) bails
/// and the next start (just past it) only ever runs at the whole view.
pub(crate) open spec fn scs_guard(q: int) -> Seq<Insn> {
    seq![Insn::CmpReg { n: 12, m: 1 }, bc(q + 1, Cond::Ne, bail_pc())]
}

/// [`scs_guard`]'s facts: [`hd`] at both words.
pub(crate) open spec fn scs_guard_f() -> Seq<Facts> {
    seq![hd(), hd()]
}

/// The guard at `q` ([`scs_guard`]) is certified from [`scs_guard_f`],
/// given [`hd`] past it.
pub(crate) proof fn lemma_scs_guard_cert(is: Seq<Insn>, fs: Seq<Facts>, sh: Shape, l: BtLay, q: int)
    requires
        lctx(is, fs, sh, l),
        8 <= q,
        at_code(is, q, scs_guard(q)),
        at_f(fs, q, scs_guard_f()),
        q + 2 < is.len(),
        fs[q + 2] == hd(),
    ensures
        forall|x: int| q <= x < q + 2 ==> #[trigger] lok(is, fs, sh, x),
{
    let t = scs_guard(q);
    let ft = scs_guard_f();
    super::btrun::lemma_at(is, q, t, 0);
    super::btrun::lemma_at(is, q, t, 1);
    assert(fs[q] == ft[0] && fs[q + 1] == ft[1]) by {
        assert(fs[q + 0] == ft[0]);
    }
    lemma_br(q + 1, bail_pc());
    assert(lok(is, fs, sh, q));
    assert(lok(is, fs, sh, q + 1));
}

/// [`scs_guard`] at `q` keeps the flags rule: its `b.ne` follows its
/// compare.
pub(crate) proof fn lemma_scs_guard_flags(is: Seq<Insn>, q: int)
    requires
        super::btemit::flags::bx(is),
        at_code(is, q, scs_guard(q)),
        0 <= q,
    ensures
        aflags_in(is, q, q + 2),
        lab(is, q),
{
    let t = scs_guard(q);
    assert forall|x: int| q <= x < q + 2 implies #[trigger] aflag_at(is, x) by {
        super::emit::flags::lemma_at(is, q, t, x);
        lemma_br(x, bail_pc());
    }
    super::emit::flags::lemma_at(is, q, t, q);
}

// ---- JS7: what a pattern puts in the words ----

/// [`rpush_insns`] is `btlowered::lowered`: its `movz` writes a site
/// (`btlowered::lemma_push`'s).
pub(crate) proof fn lemma_rpush_lowered(q: int, s: int, l: BtLay)
    requires
        0 <= s < super::btsim::nsites(l),
        super::btsim::nsites(l) <= 1023,
    ensures
        super::btlowered::lowered(rpush_insns(q, s, l), super::btlowered::cx(l)),
{
    reveal(rpush_insns);
    let c = super::btlowered::cx(l);
    let h = seq![
        Insn::AddImm { d: 16, n: 6, imm: fsb_l(l) as u32 },
        Insn::CmpReg { n: 16, m: 7 },
        bc(q + 2, Cond::Hi, bail_pc()),
        Insn::FrStr { t: 13, k: 3 },
        Insn::SubsX13 { imm: l.fb as u32 },
        bc(q + 5, Cond::Lo, bail_pc()),
        Insn::Movz { t: 11, imm: s as u32 },
        Insn::FrStr { t: 11, k: 0 },
        Insn::FrStr { t: 2, k: 1 },
        Insn::FrStr { t: 1, k: 2 },
    ];
    assert((s as u32) as int == s);
    assert(super::btlowered::lowered(h, c));
    super::btlowered::lemma_snap(0, nv(l), c);
    let t = seq![Insn::Mov { d: 6, s: 16 }];
    assert(super::btlowered::lowered(t, c));
    super::btlowered::lemma_cat(h, snap_insns(0, nv(l)), c);
    super::btlowered::lemma_cat(h + snap_insns(0, nv(l)), t, c);
    assert(rpush_insns(q, s, l) == h + snap_insns(0, nv(l)) + t);
}

/// [`sstart_insns`] is `btlowered::lowered`: its group tests read slots,
/// its pushes' `movz`s write the mark's site and the restore site; no
/// unit or count of the pattern is an immediate.
#[verifier::spinoff_prover]
pub(crate) proof fn lemma_sstart_lowered(p: Program<u8>, l: BtLay, k: int, q: int)
    requires
        0 <= l.site[k] < super::btsim::nsites(l),
        2 <= l.c0 <= super::btsim::nsites(l),
        super::btsim::nsites(l) <= 1023,
    ensures
        super::btlowered::lowered(sstart_insns(p, l, k, q), super::btlowered::cx(l)),
{
    reveal(sstart_insns);
    let c = super::btlowered::cx(l);
    let gs = scs_groups(p, k);
    let y = q + 2 + 6 * gs.len();
    let p1 = y + 8 + push_len(l);
    let p2 = p1 + 5;
    let p3 = p2 + 2 + push_len(l);
    let ch = chg_insns(q, 2);
    let cl = clist_insns(q + 2, gs, 0, y, l.back);
    let mid = sstart_mid(y);
    let ps = push_insns(y + 8, l.site[k], l);
    let gm = gmove_insns(p1);
    let c2 = chg_insns(p2, 1);
    let rp = rpush_insns(p2 + 2, rsite(l), l);
    let tl = sstart_tail(p3, l.heads[k + 1]);
    assert(sstart_insns(p, l, k, q) == ch + cl + mid + ps + gm + c2 + rp + tl);
    assert(super::btlowered::lowered(ch, c));
    super::btlowered::lemma_clist(q + 2, gs, 0, y, l.back, c);
    assert(super::btlowered::lowered(mid, c));
    super::btlowered::lemma_push(y + 8, l.site[k], l);
    assert(super::btlowered::lowered(gm, c));
    assert(super::btlowered::lowered(c2, c));
    lemma_rpush_lowered(p2 + 2, rsite(l), l);
    assert(super::btlowered::lowered(tl, c));
    super::btlowered::lemma_cat(ch, cl, c);
    super::btlowered::lemma_cat(ch + cl, mid, c);
    super::btlowered::lemma_cat(ch + cl + mid, ps, c);
    super::btlowered::lemma_cat(ch + cl + mid + ps, gm, c);
    super::btlowered::lemma_cat(ch + cl + mid + ps + gm, c2, c);
    super::btlowered::lemma_cat(ch + cl + mid + ps + gm + c2, rp, c);
    super::btlowered::lemma_cat(ch + cl + mid + ps + gm + c2 + rp, tl, c);
}

/// [`send_insns`] is `btlowered::lowered`: its compares are with site
/// ids (the closed site, `l0`, its lookaround's site and the restore
/// site, each below the site count) and its pushes' `movz`s write the
/// restore and the closed sites.
#[verifier::spinoff_prover]
pub(crate) proof fn lemma_send_lowered(q: int, l: BtLay, ms: int, next: int)
    requires
        0 <= ms < super::btsim::nsites(l),
        0 <= l.l0 < super::btsim::nsites(l),
        2 <= l.c0 <= super::btsim::nsites(l),
        super::btsim::nsites(l) <= 1023,
    ensures
        super::btlowered::lowered(send_insns(q, l, ms, next), super::btlowered::cx(l)),
{
    reveal(send_insns);
    reveal(super::btnapl::scan_n_insns);
    let c = super::btlowered::cx(l);
    let r = q + 2 + push_len(l);
    let a = r + 57;
    let d = a + 10;
    let g = d + 2 + push_len(l);
    let c1 = chg_insns(q, 1);
    let rp = rpush_insns(q + 2, rsite(l), l);
    let sc = super::btnapl::scan_n_insns(r, l);
    let mid = send_mid(r, l, ms);
    let bk = send_back(r + 49);
    let rl = repush_loop(a, l, d);
    let ch = chg_insns(d, 1);
    let ps = push_insns(d + 2, super::btnapl::csite(l), l);
    let tl = seq![b_to(g, next)];
    assert(send_insns(q, l, ms, next) == c1 + rp + sc + mid + bk + rl + ch + ps + tl);
    assert(super::btlowered::lowered(c1, c));
    lemma_rpush_lowered(q + 2, rsite(l), l);
    assert((super::btnapl::csite(l) as u32) as int == super::btnapl::csite(l));
    assert(super::btlowered::lowered(sc, c));
    assert((l.l0 as u32) as int == l.l0);
    assert((ms as u32) as int == ms);
    assert((rsite(l) as u32) as int == rsite(l));
    assert(super::btlowered::lowered(mid, c));
    assert(super::btlowered::lowered(bk, c)) by {
        reveal(send_back);
        super::btlowered::lemma_cat(send_top(r + 49), send_put(r + 51), c);
    }
    assert(super::btlowered::lowered(rl, c));
    assert(super::btlowered::lowered(ch, c));
    super::btlowered::lemma_push(d + 2, super::btnapl::csite(l), l);
    assert(super::btlowered::lowered(tl, c));
    super::btlowered::lemma_cat(c1, rp, c);
    super::btlowered::lemma_cat(c1 + rp, sc, c);
    super::btlowered::lemma_cat(c1 + rp + sc, mid, c);
    super::btlowered::lemma_cat(c1 + rp + sc + mid, bk, c);
    super::btlowered::lemma_cat(c1 + rp + sc + mid + bk, rl, c);
    super::btlowered::lemma_cat(c1 + rp + sc + mid + bk + rl, ch, c);
    super::btlowered::lemma_cat(c1 + rp + sc + mid + bk + rl + ch, ps, c);
    super::btlowered::lemma_cat(c1 + rp + sc + mid + bk + rl + ch + ps, tl, c);
}

/// [`rs_res_insns`] is `btlowered::lowered`: no compare with an
/// immediate, no `movz`.
pub(crate) proof fn lemma_rs_res_lowered(l: BtLay, q: int)
    ensures
        super::btlowered::lowered(rs_res_insns(l, q), super::btlowered::cx(l)),
{
    reveal(rs_res_insns);
}

/// [`x12_stub_insns`] is `btlowered::lowered`.
pub(crate) proof fn lemma_x12_stub_lowered(l: BtLay, q: int, to: int)
    ensures
        super::btlowered::lowered(x12_stub_insns(q, to), super::btlowered::cx(l)),
{
    reveal(x12_stub_insns);
}

// ---- The flags rule ----

/// [`rpush_insns`] keeps the flags rule (`btemit::flags::lemma_push`'s):
/// its first word is an `add`. On a prover of its own: its share swings
/// with the module's context (2.9% to 62.9% for an unrelated change).
#[verifier::spinoff_prover]
pub(crate) proof fn lemma_rpush_flags(is: Seq<Insn>, q: int, s: int, l: BtLay)
    requires
        super::btemit::flags::bx(is),
        1 <= nv(l),
        at_code(is, q, rpush_insns(q, s, l)),
    ensures
        aflags_in(is, q, q + push_len(l)),
        rpush_insns(q, s, l).len() == push_len(l),
        is[q] is AddImm,
{
    lemma_rpush_head_flags(is, q, s, l);
    reveal(rpush_insns);
    let t = rpush_insns(q, s, l);
    let sn = snap_insns(0, nv(l));
    super::btrun::lemma_snap_len(0, nv(l));
    super::emit::flags::lemma_at_sub(is, q, t, 10, sn);
    super::btemit::flags::lemma_snap_plain(0, nv(l));
    super::emit::flags::lemma_plain(is, q + 10, sn);
    super::emit::flags::lemma_at(is, q, t, q + push_len(l) - 1);
    super::emit::flags::lemma_at(is, q, t, q);
}

/// [`lemma_rpush_flags`] for the push's first ten words, on a prover of
/// its own (the split keeps each half's share low).
#[verifier::spinoff_prover]
proof fn lemma_rpush_head_flags(is: Seq<Insn>, q: int, s: int, l: BtLay)
    requires
        super::btemit::flags::bx(is),
        1 <= nv(l),
        at_code(is, q, rpush_insns(q, s, l)),
    ensures
        forall|x: int| q <= x < q + 10 ==> #[trigger] aflag_at(is, x),
{
    reveal(rpush_insns);
    let t = rpush_insns(q, s, l);
    super::btrun::lemma_snap_len(0, nv(l));
    assert forall|x: int| q <= x < q + 10 implies #[trigger] aflag_at(is, x) by {
        super::emit::flags::lemma_at(is, q, t, x);
        lemma_br(x, bail_pc());
    }
}

/// [`rs_res_insns`] at `q` keeps the flags rule.
pub(crate) proof fn lemma_rs_res_flags(is: Seq<Insn>, l: BtLay, q: int)
    requires
        super::btemit::flags::bx(is),
        at_code(is, q, rs_res_insns(l, q)),
        lab(is, l.back),
        0 <= q,
    ensures
        aflags_in(is, q, q + rs_res_len()),
        lab(is, q),
{
    reveal(rs_res_insns);
    let t = rs_res_insns(l, q);
    assert forall|x: int| q <= x < q + rs_res_len() implies #[trigger] aflag_at(is, x) by {
        super::emit::flags::lemma_at(is, q, t, x);
        lemma_br(x, bail_pc());
        lemma_br(x, l.back);
    }
    super::emit::flags::lemma_at(is, q, t, q);
}

/// [`x12_stub_insns`] at `q` keeps the flags rule.
pub(crate) proof fn lemma_x12_stub_flags(is: Seq<Insn>, q: int, to: int)
    requires
        super::btemit::flags::bx(is),
        at_code(is, q, x12_stub_insns(q, to)),
        lab(is, to),
        0 <= q,
    ensures
        aflags_in(is, q, q + x12_stub_len()),
        lab(is, q),
{
    reveal(x12_stub_insns);
    let t = x12_stub_insns(q, to);
    assert forall|x: int| q <= x < q + x12_stub_len() implies #[trigger] aflag_at(is, x) by {
        super::emit::flags::lemma_at(is, q, t, x);
        lemma_br(x, to);
        lemma_br(x, bail_pc());
    }
    super::emit::flags::lemma_at(is, q, t, q);
}

/// [`sstart_insns`]' bounds at `y`, past its group tests.
proof fn lemma_smid_flags(is: Seq<Insn>, y: int)
    requires
        super::btemit::flags::bx(is),
        at_code(is, y, sstart_mid(y)),
        0 <= y,
    ensures
        aflags_in(is, y, y + 8),
        lab(is, y),
{
    let mid = sstart_mid(y);
    assert forall|x: int| y <= x < y + 8 implies #[trigger] aflag_at(is, x) by {
        super::emit::flags::lemma_at(is, y, mid, x);
        lemma_br(x, bail_pc());
    }
    super::emit::flags::lemma_at(is, y, mid, y);
}

/// [`sstart_insns`]' group move at `p1` ([`gmove_insns`]) keeps the flags
/// rule.
proof fn lemma_gm_flags(is: Seq<Insn>, p1: int)
    requires
        super::btemit::flags::bx(is),
        at_code(is, p1, gmove_insns(p1)),
        0 <= p1,
    ensures
        aflags_in(is, p1, p1 + 5),
{
    let gm = gmove_insns(p1);
    assert forall|x: int| p1 <= x < p1 + 5 implies #[trigger] aflag_at(is, x) by {
        super::emit::flags::lemma_at(is, p1, gm, x);
        lemma_br(x, bail_pc());
    }
}

/// [`sstart_insns`]' tail at `p3` ([`sstart_tail`]) keeps the flags rule.
proof fn lemma_stail_flags(is: Seq<Insn>, p3: int, next: int)
    requires
        super::btemit::flags::bx(is),
        at_code(is, p3, sstart_tail(p3, next)),
        lab(is, next),
        0 <= p3,
    ensures
        aflags_in(is, p3, p3 + 7),
{
    let tl = sstart_tail(p3, next);
    assert forall|x: int| p3 <= x < p3 + 7 implies #[trigger] aflag_at(is, x) by {
        super::emit::flags::lemma_at(is, p3, tl, x);
        lemma_br(x, bail_pc());
        lemma_br(x, next);
    }
}

/// [`sstart_insns`] at `q` keeps the flags rule, its next head and the
/// backtrack routine each a [`lab`].
#[verifier::spinoff_prover]
pub(crate) proof fn lemma_sstart_flags(is: Seq<Insn>, p: Program<u8>, l: BtLay, k: int, q: int)
    requires
        super::btemit::flags::bx(is),
        1 <= nv(l),
        at_code(is, q, sstart_insns(p, l, k, q)),
        lab(is, l.heads[k + 1]),
        lab(is, l.back),
        0 <= q,
    ensures
        aflags_in(is, q, q + sstart_len(l, scs_groups(p, k).len() as int)),
        lab(is, q),
{
    let gs = scs_groups(p, k);
    let y = q + 2 + 6 * gs.len();
    let p1 = y + 8 + push_len(l);
    let p2 = p1 + 5;
    let p3 = p2 + 2 + push_len(l);
    let ch = chg_insns(q, 2);
    lemma_clist_len(q + 2, gs, 0, y, l.back);
    super::btrun::lemma_snap_len(0, nv(l));
    lemma_rpush_len(p2 + 2, rsite(l), l);
    lemma_sstart_code_at(is, p, l, k, q);
    super::btemit::flags::lemma_chg(is, q, 2);
    super::emit::flags::lemma_at(is, q, ch, q);
    lemma_smid_flags(is, y);
    super::btemit::flags::lemma_clist(is, q + 2, gs, 0, y, l.back);
    super::btemit::flags::lemma_push(is, y + 8, l.site[k], l);
    lemma_gm_flags(is, p1);
    super::btemit::flags::lemma_chg(is, p2, 1);
    lemma_rpush_flags(is, p2 + 2, rsite(l), l);
    lemma_stail_flags(is, p3, l.heads[k + 1]);
    super::emit::flags::lemma_in_cat(is, q, q + 2, y);
    super::emit::flags::lemma_in_cat(is, q, y, y + 8);
    super::emit::flags::lemma_in_cat(is, q, y + 8, p1);
    super::emit::flags::lemma_in_cat(is, q, p1, p2);
    super::emit::flags::lemma_in_cat(is, q, p2, p2 + 2);
    super::emit::flags::lemma_in_cat(is, q, p2 + 2, p3);
    super::emit::flags::lemma_in_cat(is, q, p3, p3 + 7);
}

/// [`send_insns`]' words from the scan's end to the repush loop
/// ([`send_mid`], [`send_back`]).
proof fn lemma_send_mid_flags(is: Seq<Insn>, l: BtLay, r: int, ms: int)
    requires
        super::btemit::flags::bx(is),
        at_code(is, r + 18, send_mid(r, l, ms)),
        at_code(is, r + 49, send_back(r + 49)),
        lab(is, r + 1),
        0 <= r,
    ensures
        aflags_in(is, r + 18, r + 57),
        lab(is, r + 18),
{
    let mid = send_mid(r, l, ms);
    let bk = send_back(r + 49);
    reveal(send_back);
    assert forall|x: int| r + 18 <= x < r + 49 implies #[trigger] aflag_at(is, x) by {
        super::emit::flags::lemma_at(is, r + 18, mid, x);
        lemma_br(x, r + 1);
        lemma_br(x, bail_pc());
    }
    assert forall|x: int| r + 49 <= x < r + 57 implies #[trigger] aflag_at(is, x) by {
        super::emit::flags::lemma_at(is, r + 49, bk, x);
        lemma_br(x, bail_pc());
    }
    super::emit::flags::lemma_in_cat(is, r + 18, r + 49, r + 57);
    super::emit::flags::lemma_at(is, r + 18, mid, r + 18);
}

/// [`send_insns`] at `q` keeps the flags rule, `next` a [`lab`].
#[verifier::spinoff_prover]
pub(crate) proof fn lemma_send_flags(is: Seq<Insn>, l: BtLay, q: int, ms: int, next: int)
    requires
        super::btemit::flags::bx(is),
        1 <= nv(l),
        at_code(is, q, send_insns(q, l, ms, next)),
        lab(is, next),
        0 <= q,
    ensures
        aflags_in(is, q, q + send_len(l)),
        lab(is, q),
{
    reveal(send_insns);
    let r = q + 2 + push_len(l);
    let a = r + 57;
    let d = a + 10;
    let g = d + 2 + push_len(l);
    let c1 = chg_insns(q, 1);
    let rp = rpush_insns(q + 2, rsite(l), l);
    let sc = super::btnapl::scan_n_insns(r, l);
    let mid = send_mid(r, l, ms);
    let bk = send_back(r + 49);
    let rl = repush_loop(a, l, d);
    let ch = chg_insns(d, 1);
    let ps = push_insns(d + 2, super::btnapl::csite(l), l);
    let tl = seq![b_to(g, next)];
    lemma_rpush_len(q + 2, rsite(l), l);
    lemma_send_back_len(r + 49);
    super::btnapl::lemma_scan_n_len(r, l);
    super::btrun::lemma_snap_len(0, nv(l));
    assert(ps.len() == push_len(l));
    assert(send_insns(q, l, ms, next) == c1 + rp + sc + mid + bk + rl + ch + ps + tl);
    lemma_at_code_split(is, q, c1 + rp + sc + mid + bk + rl + ch + ps, tl);
    lemma_at_code_split(is, q, c1 + rp + sc + mid + bk + rl + ch, ps);
    lemma_at_code_split(is, q, c1 + rp + sc + mid + bk + rl, ch);
    lemma_at_code_split(is, q, c1 + rp + sc + mid + bk, rl);
    lemma_at_code_split(is, q, c1 + rp + sc + mid, bk);
    lemma_at_code_split(is, q, c1 + rp + sc, mid);
    lemma_at_code_split(is, q, c1 + rp, sc);
    lemma_at_code_split(is, q, c1, rp);
    super::btemit::flags::lemma_chg(is, q, 1);
    super::emit::flags::lemma_at(is, q, c1, q);
    lemma_rpush_flags(is, q + 2, rsite(l), l);
    super::emit::flags::lemma_at(is, r + 18, mid, r + 18);
    assert(lab(is, r + 18));
    super::btnapl::lemma_scan_n_flags(is, l, r);
    lemma_send_mid_flags(is, l, r, ms);
    super::btemit::flags::lemma_chg(is, d, 1);
    super::emit::flags::lemma_at(is, d, ch, d);
    assert(lab(is, d));
    super::btemit::flags::lemma_rloop(is, l, a, d);
    super::btemit::flags::lemma_push(is, d + 2, super::btnapl::csite(l), l);
    super::emit::flags::lemma_at(is, g, tl, g);
    lemma_br(g, next);
    assert(aflag_at(is, g));
    super::emit::flags::lemma_in_cat(is, q, q + 2, r);
    super::emit::flags::lemma_in_cat(is, q, r, r + 18);
    super::emit::flags::lemma_in_cat(is, q, r + 18, a);
    super::emit::flags::lemma_in_cat(is, q, a, d);
    super::emit::flags::lemma_in_cat(is, q, d, d + 2);
    super::emit::flags::lemma_in_cat(is, q, d + 2, g);
    super::emit::flags::lemma_in_cat(is, q, g, g + 1);
}

// ---- The builders ----

/// Appends [`rpush_insns`] at `q` for site `s` to `out`.
pub(crate) fn rpush_b(out: &mut Ops, q: usize, s: u32, l: &BtLayout)
    requires
        q < 0x3000_0000,
        l.nslots + l.nregs + 1 <= super::btenc::MAX_VARS,
        l.fb < 0x1000,
        old(out).low(),
    ensures
        final(out).low(),
        final(out)@ == old(out)@ + rpush_insns(q as int, s as int, l.lay()),
        final(out)@.len() == old(out)@.len() + push_len(l.lay()),
{
    let ghost start = old(out)@;
    let nv = nv_x(l);
    out.push(Op::AddImm { d: 16, n: 6, imm: 8 * (4 + nv) });
    out.push(Op::CmpReg { n: 16, m: 7 });
    out.push(bc_x(q + 2, Cond::Hi, 4));
    out.push(Op::StoreFrame { t: 13, k: 3 });
    out.push(Op::ChargeHeap { imm: l.fb });
    out.push(bc_x(q + 5, Cond::Lo, 4));
    out.push(Op::SetW { t: 11, imm: s });
    out.push(Op::StoreFrame { t: 11, k: 0 });
    out.push(Op::StoreFrame { t: 2, k: 1 });
    out.push(Op::StoreFrame { t: 1, k: 2 });
    super::btvalidate::snap_b(out, nv);
    out.push(Op::Mov { d: 6, s: 16 });
    proof {
        reveal(rpush_insns);
        super::btrun::lemma_snap_len(0, nv as int);
    }
    assert(out@ =~= start + rpush_insns(q as int, s as int, l.lay()));
}

/// The index of the list the scan_substring at `k` scans
/// ([`scs_groups`]), for one with a group.
fn scs_li_x(p: &Program<u8>, k: usize) -> (r: usize)
    requires
        k < p.insts@.len(),
        scs_groups(*p, k as int).len() > 0,
    ensures
        r < p.lists@.len(),
        p.lists@[r as int]@ == scs_groups(*p, k as int),
{
    match p.insts[k] {
        Inst::LookStart { look, .. } => match look.kind {
            LookKind::ScanSubstring { list } => list as usize,
            _ => 0,
        },
        _ => 0,
    }
}

/// Appends `btsim::clist_insns` over `gs` at `q` to `out`: the first set
/// group's test, six words a group (`btvalidate::cond_b`'s loop).
fn sclist_b(out: &mut Ops, gs: &Vec<u32>, q: usize, yes: usize, no: usize)
    requires
        1 <= gs@.len() <= 64,
        forall|i: int| 0 <= i < gs@.len() ==> #[trigger] gs@[i] <= MAX_CAPS,
        q < 0x0800_0100,
        yes < 0x0800_1000,
        no < 0x1000_0000,
        old(out).low(),
    ensures
        final(out).low(),
        final(out)@ == old(out)@ + clist_insns(q as int, gs@, 0, yes as int, no as int),
{
    let ghost start = old(out)@;
    let m = gs.len();
    let mut i: usize = 0;
    while i < m
        invariant
            i <= m == gs@.len() <= 64,
            forall|j: int| 0 <= j < gs@.len() ==> #[trigger] gs@[j] <= MAX_CAPS,
            q < 0x0800_0100,
            yes < 0x0800_1000,
            no < 0x1000_0000,
            out.low(),
            out@ + clist_insns(q + 6 * i, gs@, i as int, yes as int, no as int) == start + clist_insns(
                q as int,
                gs@,
                0,
                yes as int,
                no as int,
            ),
        decreases m - i,
    {
        let g = gs[i];
        let ghost before = out@;
        let ghost a = q + 6 * i;
        super::btvalidate::cgrp_b(out, q + 6 * i, g, i + 1 == m, yes, no);
        assert(clist_insns(a, gs@, i as int, yes as int, no as int) == super::btsim::cgrp_insns(
            a,
            g as int,
            i == gs@.len() - 1,
            yes as int,
            no as int,
        ) + clist_insns(a + 6, gs@, i + 1, yes as int, no as int));
        assert(out@ + clist_insns(q + 6 * (i + 1), gs@, i + 1, yes as int, no as int) =~= before + clist_insns(
            a,
            gs@,
            i as int,
            yes as int,
            no as int,
        ));
        i += 1;
    }
    assert(clist_insns(q + 6 * m, gs@, m as int, yes as int, no as int) =~= Seq::<Insn>::empty());
    assert(out@ =~= start + clist_insns(q as int, gs@, 0, yes as int, no as int));
}

/// What [`sstart_b`] reads of the layout and the program at `k`: the
/// builders' bounds, the restore site, the mark's site and the next head
/// within reach, and a list of one to 64 groups, each a capture's.
pub(crate) open spec fn sstart_pre(p: Program<u8>, l: &BtLayout, k: int) -> bool {
    let gs = scs_groups(p, k);
    &&& super::btnapl::bld_pre(l)
    &&& 2 <= l.c0
    &&& l.back < 0x1000_0000
    &&& 0 <= k
    &&& k + 1 < p.insts@.len()
    &&& p.insts@.len() == l.heads@.len()
    &&& p.insts@.len() == l.site@.len()
    &&& p.insts@.len() < 0x1000
    &&& l.heads@[k + 1] < 0x0800_0000
    &&& l.site@[k] < 0x100
    &&& 1 <= gs.len() <= 64
    &&& forall|i: int| 0 <= i < gs.len() ==> #[trigger] gs[i] <= MAX_CAPS
}

/// Appends [`sstart_insns`] for the scan_substring at `k` at `q` to `out`.
pub(crate) fn sstart_b(out: &mut Ops, p: &Program<u8>, l: &BtLayout, k: usize, q: usize)
    requires
        sstart_pre(*p, l, k as int),
        q < 0x0800_0010,
        old(out).low(),
    ensures
        final(out).low(),
        final(out)@ == old(out)@ + sstart_insns(*p, l.lay(), k as int, q as int),
{
    let ghost start = old(out)@;
    let ghost lay = l.lay();
    let li = scs_li_x(p, k);
    let gs = &p.lists[li];
    let m = gs.len();
    let nv = nv_x(l) as usize;
    let pl = 11 + 2 * nv;
    let y = q + 2 + 6 * m;
    let p1 = y + 8 + pl;
    let p2 = p1 + 5;
    let p3 = p2 + 2 + pl;
    let ms = l.site[k];
    let nh = l.heads[k + 1];
    assert(lay.site[k as int] == ms as int);
    assert(lay.heads[k + 1] == nh as int);
    assert(lay.back == l.back as int);
    super::btvalidate::chg_b(out, q, 2);
    let ghost s1 = out@;
    sclist_b(out, gs, q + 2, y, l.back);
    let ghost s2 = out@;
    smid_b(out, y);
    let ghost s3 = out@;
    push_b(out, y + 8, ms, l);
    let ghost s4 = out@;
    gmove_b(out, p1);
    let ghost s5 = out@;
    super::btvalidate::chg_b(out, p2, 1);
    let ghost s6 = out@;
    rpush_b(out, p2 + 2, l.c0 - 2, l);
    let ghost s7 = out@;
    stail_b(out, p3, nh);
    proof {
        reveal(sstart_insns);
        assert(push_len(lay) == pl as int);
        let gsq = scs_groups(*p, k as int);
        assert(gsq.len() == m);
        let ch = chg_insns(q as int, 2);
        let cl = clist_insns(q + 2, gsq, 0, y as int, lay.back);
        let md = sstart_mid(y as int);
        let ps = push_insns(y + 8, lay.site[k as int], lay);
        let gm = gmove_insns(p1 as int);
        let c2 = chg_insns(p2 as int, 1);
        let rp = rpush_insns(p2 + 2, rsite(lay), lay);
        let tl = sstart_tail(p3 as int, lay.heads[k + 1]);
        assert(sstart_insns(*p, lay, k as int, q as int) == ch + cl + md + ps + gm + c2 + rp + tl);
        lemma_app(start, ch, cl, s1, s2);
        lemma_app(start, ch + cl, md, s2, s3);
        lemma_app(start, ch + cl + md, ps, s3, s4);
        lemma_app(start, ch + cl + md + ps, gm, s4, s5);
        lemma_app(start, ch + cl + md + ps + gm, c2, s5, s6);
        lemma_app(start, ch + cl + md + ps + gm + c2, rp, s6, s7);
        lemma_app(start, ch + cl + md + ps + gm + c2 + rp, tl, s7, out@);
    }
}

/// Appends [`sstart_mid`] at `y` to `out`.
fn smid_b(out: &mut Ops, y: usize)
    requires
        y < 0x1000_0000,
        old(out).low(),
    ensures
        final(out).low(),
        final(out)@ == old(out)@ + sstart_mid(y as int),
{
    let ghost start = old(out)@;
    out.push(Op::LoadBlk { t: 11, k: B_FLOOR });
    out.push(Op::CmpReg { n: 11, m: 15 });
    out.push(bc_x(y + 2, Cond::Hi, 4));
    out.push(Op::CmpReg { n: 15, m: 14 });
    out.push(bc_x(y + 4, Cond::Hi, 4));
    out.push(Op::AddImm { d: 11, n: 14, imm: 0 });
    out.push(Op::CmpReg { n: 11, m: 1 });
    out.push(bc_x(y + 7, Cond::Hi, 4));
    assert(out@ =~= start + sstart_mid(y as int));
}

/// Appends `btsim::gmove_insns` at `q` to `out`.
fn gmove_b(out: &mut Ops, q: usize)
    requires
        q < 0x1000_0000,
        old(out).low(),
    ensures
        final(out).low(),
        final(out)@ == old(out)@ + gmove_insns(q as int),
{
    let ghost start = old(out)@;
    out.push(Op::AddImm { d: 11, n: 15, imm: 0 });
    out.push(Op::StoreBlk { t: 11, k: B_END });
    out.push(Op::LoadBlk { t: 2, k: B_END });
    out.push(Op::CmpPosLen);
    out.push(bc_x(q + 4, Cond::Hi, 4));
    assert(out@ =~= start + gmove_insns(q as int));
}

/// Appends [`sstart_tail`] at `p3` to `out`.
fn stail_b(out: &mut Ops, p3: usize, next: usize)
    requires
        p3 < 0x1000_0000,
        next < 0x1000_0000,
        old(out).low(),
    ensures
        final(out).low(),
        final(out)@ == old(out)@ + sstart_tail(p3 as int, next as int),
{
    let ghost start = old(out)@;
    out.push(Op::AddImm { d: 11, n: 14, imm: 0 });
    out.push(Op::CmpReg { n: 11, m: 1 });
    out.push(bc_x(p3 + 2, Cond::Hi, 4));
    out.push(Op::Mov { d: 1, s: 11 });
    out.push(Op::CmpPosLen);
    out.push(bc_x(p3 + 5, Cond::Hi, 4));
    out.push(b_to_x(p3 + 6, next));
    assert(out@ =~= start + sstart_tail(p3 as int, next as int));
}

/// Appends [`send_mid`] at `r + 18` to `out`.
fn send_mid_b(out: &mut Ops, r: usize, l: &BtLayout, ms: u32)
    requires
        super::btnapl::bld_pre(l),
        2 <= l.c0,
        r < 0x0800_1000,
        old(out).low(),
    ensures
        final(out).low(),
        final(out)@ == old(out)@ + send_mid(r as int, l.lay(), ms as int),
{
    let ghost start = old(out)@;
    let fs = 8 * (4 + nv_x(l));
    out.push(Op::CmpWImm { n: 9, imm: l.l0 });
    out.push(bc_x(r + 19, Cond::Lo, r + 1));
    out.push(Op::CmpWImm { n: 9, imm: ms });
    out.push(bc_x(r + 21, Cond::Ne, 4));
    out.push(Op::ChargeCalls { imm: 1 });
    out.push(bc_x(r + 23, Cond::Lo, 4));
    out.push(Op::AddImm { d: 16, n: 6, imm: fs });
    out.push(Op::CmpReg { n: 16, m: 7 });
    out.push(bc_x(r + 26, Cond::Hi, 4));
    out.push(Op::Mov { d: 6, s: 16 });
    out.push(Op::ChargeCalls { imm: 1 });
    out.push(bc_x(r + 29, Cond::Lo, 4));
    out.push(Op::AddImm { d: 16, n: 6, imm: fs });
    out.push(Op::CmpReg { n: 16, m: 7 });
    out.push(bc_x(r + 32, Cond::Hi, 4));
    out.push(Op::Mov { d: 6, s: 16 });
    out.push(Op::SubImm { d: 16, n: 6, imm: fs });
    out.push(Op::CmpReg { n: 16, m: 4 });
    out.push(bc_x(r + 36, Cond::Lo, 4));
    out.push(Op::LoadFrame { t: 9, k: 0 });
    out.push(Op::CmpWImm { n: 9, imm: l.c0 - 2 });
    out.push(bc_x(r + 39, Cond::Ne, 4));
    out.push(Op::LoadFrame { t: 11, k: 2 });
    out.push(Op::StoreBlk { t: 11, k: B_END });
    out.push(Op::Mov { d: 6, s: 16 });
    out.push(Op::SubImm { d: 16, n: 6, imm: fs });
    out.push(Op::CmpReg { n: 16, m: 4 });
    out.push(bc_x(r + 45, Cond::Lo, 4));
    out.push(Op::Mov { d: 6, s: 16 });
    out.push(Op::LoadFrame { t: 2, k: 1 });
    out.push(Op::LoadBlk { t: 15, k: B_ZERO });
    assert(out@ =~= start + send_mid(r as int, l.lay(), ms as int));
}

/// Appends [`send_back`] at `t` to `out`.
fn send_back_b(out: &mut Ops, t: usize)
    requires
        t < 0x1000_0000,
        old(out).low(),
    ensures
        final(out).low(),
        final(out)@ == old(out)@ + send_back(t as int),
{
    let ghost start = old(out)@;
    out.push(Op::AddImm { d: 11, n: 14, imm: 2 });
    out.push(cbx_x(t + 1, 11, false, 4));
    out.push(Op::LoadBlk { t: 11, k: B_END });
    out.push(Op::CmpReg { n: 11, m: 12 });
    out.push(bc_x(t + 4, Cond::Hi, 4));
    out.push(Op::Mov { d: 1, s: 11 });
    out.push(Op::CmpPosLen);
    out.push(bc_x(t + 7, Cond::Hi, 4));
    reveal(send_back);
    assert(out@ =~= start + send_back(t as int));
}

/// Appends [`send_insns`] at `q` to `out`.
pub(crate) fn send_b(out: &mut Ops, q: usize, l: &BtLayout, ms: u32, next: usize)
    requires
        super::btnapl::bld_pre(l),
        2 <= l.c0,
        q < 0x0800_0010,
        next < 0x0800_0000,
        ms < 0x100,
        old(out).low(),
    ensures
        final(out).low(),
        final(out)@ == old(out)@ + send_insns(q as int, l.lay(), ms as int, next as int),
{
    let ghost start = old(out)@;
    let ghost lay = l.lay();
    let nv = nv_x(l) as usize;
    let pl = 11 + 2 * nv;
    let r = q + 2 + pl;
    let a = r + 57;
    let d = a + 10;
    let g = d + 2 + pl;
    super::btvalidate::chg_b(out, q, 1);
    let ghost s0 = out@;
    rpush_b(out, q + 2, l.c0 - 2, l);
    let ghost s1 = out@;
    super::btnapl::scan_n_b(out, r, l);
    let ghost s2 = out@;
    send_mid_b(out, r, l, ms);
    let ghost s3 = out@;
    send_back_b(out, r + 49);
    let ghost s3b = out@;
    super::btrecurse::repush_loop_b(out, a, l, d);
    let ghost s4 = out@;
    super::btvalidate::chg_b(out, d, 1);
    let ghost s5 = out@;
    push_b(out, d + 2, l.c0 - 1, l);
    let ghost s6 = out@;
    out.push(b_to_x(g, next));
    proof {
        assert(push_len(lay) == pl as int);
        let c1 = chg_insns(q as int, 1);
        let rp = rpush_insns(q + 2, rsite(lay), lay);
        let sc = super::btnapl::scan_n_insns(r as int, lay);
        let md = send_mid(r as int, lay, ms as int);
        let bk = send_back(r + 49);
        let rl = repush_loop(a as int, lay, d as int);
        let ch = chg_insns(d as int, 1);
        let ps = push_insns(d + 2, super::btnapl::csite(lay), lay);
        let tl = seq![b_to(g as int, next as int)];
        assert(out@ == s6 + tl);
        lemma_send_parts(q as int, lay, ms as int, next as int);
        lemma_app(start, c1, rp, s0, s1);
        lemma_app(start, c1 + rp, sc, s1, s2);
        lemma_app(start, c1 + rp + sc, md, s2, s3);
        lemma_app(start, c1 + rp + sc + md, bk, s3, s3b);
        lemma_app(start, c1 + rp + sc + md + bk, rl, s3b, s4);
        lemma_app(start, c1 + rp + sc + md + bk + rl, ch, s4, s5);
        lemma_app(start, c1 + rp + sc + md + bk + rl + ch, ps, s5, s6);
        lemma_app(start, c1 + rp + sc + md + bk + rl + ch + ps, tl, s6, out@);
    }
}

/// A builder's output after a part: `start` with the parts so far, then
/// the new part.
proof fn lemma_app(start: Seq<Insn>, x: Seq<Insn>, part: Seq<Insn>, s0: Seq<Insn>, s1: Seq<Insn>)
    requires
        s0 == start + x,
        s1 == s0 + part,
    ensures
        s1 == start + (x + part),
{
    vstd::seq_lib::lemma_concat_associative(start, x, part);
}

/// [`send_insns`] is its parts in turn.
proof fn lemma_send_parts(q: int, l: BtLay, ms: int, next: int)
    ensures
        ({
            let r = q + 2 + push_len(l);
            let a = r + 57;
            let d = a + 10;
            let g = d + 2 + push_len(l);
            send_insns(q, l, ms, next) == chg_insns(q, 1) + rpush_insns(q + 2, rsite(l), l)
                + super::btnapl::scan_n_insns(r, l) + send_mid(r, l, ms) + send_back(r + 49) + repush_loop(a, l, d)
                + chg_insns(d, 1) + push_insns(d + 2, super::btnapl::csite(l), l) + seq![b_to(g, next)]
        }),
{
    reveal(send_insns);
}

/// Appends [`rs_res_insns`] at `q` to `out`.
pub(crate) fn rs_res_b(out: &mut Ops, q: usize, l: &BtLayout)
    requires
        q < 0x0800_0010,
        l.back < 0x1000_0000,
        old(out).low(),
    ensures
        final(out).low(),
        final(out)@ == old(out)@ + rs_res_insns(l.lay(), q as int),
{
    let ghost start = old(out)@;
    out.push(Op::AddImm { d: 11, n: 14, imm: 0 });
    out.push(Op::CmpReg { n: 11, m: 12 });
    out.push(bc_x(q + 2, Cond::Hi, 4));
    out.push(Op::Mov { d: 1, s: 11 });
    out.push(Op::CmpPosLen);
    out.push(bc_x(q + 5, Cond::Hi, 4));
    out.push(Op::ChargeCalls { imm: 1 });
    out.push(bc_x(q + 7, Cond::Lo, 4));
    out.push(b_to_x(q + 8, l.back));
    proof {
        reveal(rs_res_insns);
    }
    assert(out@ =~= start + rs_res_insns(l.lay(), q as int));
}

/// Appends [`x12_stub_insns`] at `q` to `out`.
pub(crate) fn x12_stub_b(out: &mut Ops, q: usize, to: usize)
    requires
        q < 0x2000_0000,
        to < 0x2000_0000,
        old(out).low(),
    ensures
        final(out).low(),
        final(out)@ == old(out)@ + x12_stub_insns(q as int, to as int),
{
    let ghost start = old(out)@;
    out.push(Op::Mov { d: 12, s: 1 });
    out.push(Op::LoadBlk { t: 8, k: 0 });
    out.push(Op::LoadBlk { t: 13, k: 1 });
    super::btvalidate::chg_b(out, q + 3, 1);
    out.push(Op::CmpPosLen);
    out.push(b_to_x(q + 6, to));
    proof {
        reveal(x12_stub_insns);
    }
    assert(out@ =~= start + x12_stub_insns(q as int, to as int));
}

/// Appends [`scs_guard`] at `q` to `out`.
pub(crate) fn scs_guard_b(out: &mut Ops, q: usize)
    requires
        q < 0x2000_0000,
        old(out).low(),
    ensures
        final(out).low(),
        final(out)@ == old(out)@ + scs_guard(q as int),
{
    let ghost start = old(out)@;
    out.push(Op::CmpReg { n: 12, m: 1 });
    out.push(bc_x(q + 1, Cond::Ne, 4));
    assert(out@ =~= start + scs_guard(q as int));
}

// ---- JS3': the machine side of the restore site's resume ----

/// The run of the restore site's resume at `q` ([`rs_res_insns`]) from
/// `d`, the backtrack routine having left the popped frame's end in x14:
/// with that end above x12 (the whole length), the position above it, or
/// no call left, the bail exit; else the backtrack routine, x1 (and x11)
/// the end, one call fewer, everything else kept. The machine part of
/// the step from a prefix view's `btnative::rel_core` back toward
/// `rel_whole` at a pop (BT-view, JIT-LOOK-view.md; it supersedes
/// JIT-LOOK-send.md item 9).
pub(crate) proof fn lemma_rs_res_run(is: Seq<Insn>, mem: super::btsim::BMem, l: BtLay, d: super::btsim::Bm, q: int) -> (r: (
    nat,
    super::btsim::Bm,
))
    requires
        at_code(is, q, rs_res_insns(l, q)),
        d.m.pc == q,
        super::btrun::regs_ok(d.m),
        super::btrun::place(q),
        super::btrun::place(q + 8),
        super::btrun::place(l.back),
        8 <= l.back,
    ensures
        super::btsim::exec_b(is, d, mem, r.0) == Some(r.1),
        r.0 >= 1,
        super::btrun::regs_ok(r.1.m),
        r.1.m.pc == bail_pc() || r.1.m.pc == l.back,
        r.1.m.pc == l.back ==> {
            &&& d.m.x[14] <= d.m.x[12]
            &&& d.m.x[2] <= d.m.x[14]
            &&& super::check::w32(d.m.x[8]) >= 1
            &&& r.1.m.x[8] == super::check::w32(d.m.x[8]) - 1
            &&& r.1.m.x[1] == d.m.x[14]
            &&& r.1.m.x[11] == d.m.x[14]
            &&& forall|x: int| 0 <= x < 32 && x != 1 && x != 8 && x != 11 ==> #[trigger] r.1.m.x[x] == d.m.x[x]
            &&& r.1.blk == d.blk
            &&& r.1.fr == d.fr
        },
        // Nothing loaded from the subject (x1 put back past the view).
        ld_free(is, d, mem, r.0),
{
    use super::btrun::{lemma_at, lemma_s, lemma_s_bc, lemma_s_cmpreg, lemma_s_cmp21, lemma_then};
    use super::btsim::exec_b;
    reveal(rs_res_insns);
    reveal(super::check::step_bt);
    let t = rs_res_insns(l, q);
    let e = d.m.x[14];
    assert(super::btrun::place(bail_pc()));
    // add x11, x14, #0
    lemma_at(is, q, t, 0);
    lemma_s(is, d, mem, Insn::AddImm { d: 11, n: 14, imm: 0 });
    vstd::arithmetic::div_mod::lemma_small_mod(e as nat, super::check::m64() as nat);
    let c1 = exec_b(is, d, mem, 1)->0;
    assert(c1.m.x == d.m.x.update(11, e) && c1.m.pc == q + 1 && c1.blk == d.blk && c1.fr == d.fr);
    // cmp x11, x12; b.hi bail
    lemma_at(is, q, t, 1);
    lemma_s_cmpreg(is, c1, mem, 11, 12);
    let c2 = exec_b(is, c1, mem, 1)->0;
    lemma_then(is, d, c1, c2, mem, 1, 1);
    lemma_at(is, q, t, 2);
    lemma_s_bc(is, c2, mem, Cond::Hi, bail_pc());
    let c3 = exec_b(is, c2, mem, 1)->0;
    lemma_then(is, d, c2, c3, mem, 2, 1);
    lemma_ld_one(is, d, mem);
    lemma_ld_more(is, d, mem, 1, c1);
    lemma_ld_more(is, d, mem, 2, c2);
    if e > d.m.x[12] {
        return (3, c3);
    }
    // mov x1, x11
    lemma_at(is, q, t, 3);
    lemma_s(is, c3, mem, Insn::Mov { d: 1, s: 11 });
    let c4 = exec_b(is, c3, mem, 1)->0;
    assert(c4.m.x == c3.m.x.update(1, e) && c4.m.pc == q + 4);
    lemma_then(is, d, c3, c4, mem, 3, 1);
    // cmp x2, x1; b.hi bail
    lemma_at(is, q, t, 4);
    lemma_s_cmp21(is, c4, mem);
    let c5 = exec_b(is, c4, mem, 1)->0;
    lemma_then(is, d, c4, c5, mem, 4, 1);
    lemma_at(is, q, t, 5);
    lemma_s_bc(is, c5, mem, Cond::Hi, bail_pc());
    let c6 = exec_b(is, c5, mem, 1)->0;
    lemma_then(is, d, c5, c6, mem, 5, 1);
    lemma_ld_more(is, d, mem, 3, c3);
    lemma_ld_more(is, d, mem, 4, c4);
    lemma_ld_more(is, d, mem, 5, c5);
    if d.m.x[2] > e {
        return (6, c6);
    }
    // the charge, then b back
    let ch = chg_insns(q + 6, 1);
    let tl = seq![b_to(q + 8, l.back)];
    assert(t.subrange(6, 8) =~= ch);
    assert forall|j: int| 0 <= j < ch.len() implies is[q + 6 + j] == #[trigger] ch[j] by {
        lemma_at(is, q, t, 6 + j);
    }
    assert(at_code(is, q + 6, ch));
    let (j7, c8) = super::btrun::lemma_charge(is, c6, mem, q + 6, 1);
    lemma_then(is, d, c6, c8, mem, 6, j7);
    lemma_ld_then(is, d, c6, mem, 6, j7);
    if c8.m.pc == bail_pc() {
        return (6 + j7, c8);
    }
    lemma_at(is, q, t, 8);
    super::btrun::lemma_s_b(is, c8, mem, l.back);
    let c9 = exec_b(is, c8, mem, 1)->0;
    lemma_then(is, d, c8, c9, mem, 6 + j7, 1);
    lemma_ld_more(is, d, mem, 6 + j7, c8);
    (9, c9)
}

/// The run of [`sstart_mid`] at `y`: the floor word, `from` (x15), `to`
/// (x14) and the current end (x1) in order, else the bail exit; x11 is
/// `to` past it, all else kept.
pub(crate) proof fn lemma_smid_run(is: Seq<Insn>, c: super::btsim::Bm, mem: super::btsim::BMem, y: int) -> (r: (
    nat,
    super::btsim::Bm,
))
    requires
        at_code(is, y, sstart_mid(y)),
        c.m.pc == y,
        super::btrun::regs_ok(c.m),
        super::btrun::place(y),
        super::btrun::place(y + 8),
        (B_FLOOR as int) < c.blk.len(),
        0 <= c.blk[B_FLOOR as int] < super::check::m64(),
    ensures
        r.0 >= 1,
        super::btsim::exec_b(is, c, mem, r.0) == Some(r.1),
        r.1.blk == c.blk,
        r.1.fr == c.fr,
        super::btrun::regs_ok(r.1.m),
        r.1.m.pc == bail_pc() || r.1.m.pc == y + 8,
        r.1.m.pc == y + 8 ==> {
            &&& c.blk[B_FLOOR as int] <= c.m.x[15] <= c.m.x[14] <= c.m.x[1]
            &&& r.1.m.x[11] == c.m.x[14]
            &&& forall|x: int| 0 <= x < 32 && x != 11 ==> #[trigger] r.1.m.x[x] == c.m.x[x]
        },
        // x1 is kept up to the landing (main's (A)).
        x1_kept(is, c, mem, r.0),
{
    use super::btrun::{lemma_at, lemma_s, lemma_s_bc, lemma_s_cmpreg, lemma_s_ldr, lemma_then};
    use super::btsim::exec_b;
    reveal(super::check::step_bt);
    let t = sstart_mid(y);
    assert(super::btrun::place(bail_pc()));
    let fl = c.blk[B_FLOOR as int];
    // ldr x11, [floor]
    lemma_at(is, y, t, 0);
    lemma_s_ldr(is, c, mem, 11, B_FLOOR);
    let c1 = exec_b(is, c, mem, 1)->0;
    // cmp x11, x15; b.hi bail
    lemma_at(is, y, t, 1);
    lemma_s_cmpreg(is, c1, mem, 11, 15);
    let c2 = exec_b(is, c1, mem, 1)->0;
    lemma_then(is, c, c1, c2, mem, 1, 1);
    lemma_at(is, y, t, 2);
    lemma_s_bc(is, c2, mem, Cond::Hi, bail_pc());
    let c3 = exec_b(is, c2, mem, 1)->0;
    lemma_then(is, c, c2, c3, mem, 2, 1);
    lemma_x1_more(is, c, mem, 1, c1);
    lemma_x1_more(is, c, mem, 2, c2);
    if fl > c.m.x[15] {
        return (3, c3);
    }
    // cmp x15, x14; b.hi bail
    lemma_at(is, y, t, 3);
    lemma_s_cmpreg(is, c3, mem, 15, 14);
    let c4 = exec_b(is, c3, mem, 1)->0;
    lemma_then(is, c, c3, c4, mem, 3, 1);
    lemma_at(is, y, t, 4);
    lemma_s_bc(is, c4, mem, Cond::Hi, bail_pc());
    let c5 = exec_b(is, c4, mem, 1)->0;
    lemma_then(is, c, c4, c5, mem, 4, 1);
    lemma_x1_more(is, c, mem, 3, c3);
    lemma_x1_more(is, c, mem, 4, c4);
    if c.m.x[15] > c.m.x[14] {
        return (5, c5);
    }
    // add x11, x14, #0
    lemma_at(is, y, t, 5);
    lemma_s(is, c5, mem, Insn::AddImm { d: 11, n: 14, imm: 0 });
    vstd::arithmetic::div_mod::lemma_small_mod(c.m.x[14] as nat, super::check::m64() as nat);
    let c6 = exec_b(is, c5, mem, 1)->0;
    lemma_then(is, c, c5, c6, mem, 5, 1);
    assert(c6.m.x == c5.m.x.update(11, c.m.x[14]));
    // cmp x11, x1; b.hi bail
    lemma_at(is, y, t, 6);
    lemma_s_cmpreg(is, c6, mem, 11, 1);
    let c7 = exec_b(is, c6, mem, 1)->0;
    lemma_then(is, c, c6, c7, mem, 6, 1);
    lemma_at(is, y, t, 7);
    lemma_s_bc(is, c7, mem, Cond::Hi, bail_pc());
    let c8 = exec_b(is, c7, mem, 1)->0;
    lemma_then(is, c, c7, c8, mem, 7, 1);
    lemma_x1_more(is, c, mem, 5, c5);
    lemma_x1_more(is, c, mem, 6, c6);
    lemma_x1_more(is, c, mem, 7, c7);
    (8, c8)
}

/// The run of [`sstart_tail`] at `p3`: the end lowered to `to` (x14,
/// guarded `cmp x11, x1`), the position bounded by it, on at `next`; or
/// the bail exit. x1 and x11 are `to` past it, all else kept.
pub(crate) proof fn lemma_stail_run(is: Seq<Insn>, c: super::btsim::Bm, mem: super::btsim::BMem, p3: int, next: int) -> (r: (
    nat,
    super::btsim::Bm,
))
    requires
        at_code(is, p3, sstart_tail(p3, next)),
        c.m.pc == p3,
        super::btrun::regs_ok(c.m),
        super::btrun::place(p3),
        super::btrun::place(p3 + 6),
        super::btrun::place(next),
        next != bail_pc(),
    ensures
        r.0 >= 1,
        super::btsim::exec_b(is, c, mem, r.0) == Some(r.1),
        r.1.blk == c.blk,
        r.1.fr == c.fr,
        super::btrun::regs_ok(r.1.m),
        r.1.m.pc == bail_pc() || r.1.m.pc == next,
        r.1.m.pc == next ==> {
            &&& c.m.x[2] <= c.m.x[14] <= c.m.x[1]
            &&& r.1.m.x[1] == c.m.x[14]
            &&& r.1.m.x[11] == c.m.x[14]
            &&& forall|x: int| 0 <= x < 32 && x != 1 && x != 11 ==> #[trigger] r.1.m.x[x] == c.m.x[x]
        },
        // x1 only lowered up to the landing (main's (A)).
        x1_le(is, c, mem, r.0, c.m.x[1]),
{
    use super::btrun::{lemma_at, lemma_s, lemma_s_bc, lemma_s_cmp21, lemma_s_cmpreg, lemma_then};
    use super::btsim::exec_b;
    reveal(super::check::step_bt);
    let t = sstart_tail(p3, next);
    assert(super::btrun::place(bail_pc()));
    let e = c.m.x[14];
    // add x11, x14, #0
    lemma_at(is, p3, t, 0);
    lemma_s(is, c, mem, Insn::AddImm { d: 11, n: 14, imm: 0 });
    vstd::arithmetic::div_mod::lemma_small_mod(e as nat, super::check::m64() as nat);
    let c1 = exec_b(is, c, mem, 1)->0;
    assert(c1.m.x == c.m.x.update(11, e) && c1.m.pc == p3 + 1);
    // cmp x11, x1; b.hi bail
    lemma_at(is, p3, t, 1);
    lemma_s_cmpreg(is, c1, mem, 11, 1);
    let c2 = exec_b(is, c1, mem, 1)->0;
    lemma_then(is, c, c1, c2, mem, 1, 1);
    lemma_at(is, p3, t, 2);
    lemma_s_bc(is, c2, mem, Cond::Hi, bail_pc());
    let c3 = exec_b(is, c2, mem, 1)->0;
    lemma_then(is, c, c2, c3, mem, 2, 1);
    let n1 = c.m.x[1];
    lemma_x1_more(is, c, mem, 1, c1);
    lemma_x1_more(is, c, mem, 2, c2);
    if e > c.m.x[1] {
        lemma_x1_kept_le(is, c, mem, 3, n1);
        return (3, c3);
    }
    // mov x1, x11
    lemma_at(is, p3, t, 3);
    lemma_s(is, c3, mem, Insn::Mov { d: 1, s: 11 });
    let c4 = exec_b(is, c3, mem, 1)->0;
    assert(c4.m.x == c3.m.x.update(1, e) && c4.m.pc == p3 + 4);
    lemma_then(is, c, c3, c4, mem, 3, 1);
    lemma_x1_more(is, c, mem, 3, c3);
    lemma_x1_kept_le(is, c, mem, 4, n1);
    // cmp x2, x1; b.hi bail
    lemma_at(is, p3, t, 4);
    lemma_s_cmp21(is, c4, mem);
    let c5 = exec_b(is, c4, mem, 1)->0;
    lemma_then(is, c, c4, c5, mem, 4, 1);
    lemma_at(is, p3, t, 5);
    lemma_s_bc(is, c5, mem, Cond::Hi, bail_pc());
    let c6 = exec_b(is, c5, mem, 1)->0;
    lemma_then(is, c, c5, c6, mem, 5, 1);
    lemma_then(is, c4, c5, c6, mem, 1, 1);
    lemma_x1_more(is, c4, mem, 1, c5);
    if c.m.x[2] > e {
        lemma_x1_kept_le(is, c4, mem, 2, n1);
        lemma_x1_le_then(is, c, c4, mem, 4, 2, n1);
        return (6, c6);
    }
    // b next
    lemma_at(is, p3, t, 6);
    super::btrun::lemma_s_b(is, c6, mem, next);
    let c7 = exec_b(is, c6, mem, 1)->0;
    lemma_then(is, c, c6, c7, mem, 6, 1);
    lemma_x1_more(is, c4, mem, 2, c6);
    lemma_x1_kept_le(is, c4, mem, 3, n1);
    lemma_x1_le_then(is, c, c4, mem, 4, 3, n1);
    (7, c7)
}

/// The run of `btsim::gmove_insns` at `q`: x15 into `B_END` and back into
/// x2, bounded by x1, else the bail exit.
pub(crate) proof fn lemma_gmove_run(is: Seq<Insn>, c: super::btsim::Bm, mem: super::btsim::BMem, q: int) -> (r: (
    nat,
    super::btsim::Bm,
))
    requires
        at_code(is, q, gmove_insns(q)),
        c.m.pc == q,
        super::btrun::regs_ok(c.m),
        super::btrun::place(q),
        super::btrun::place(q + 5),
        (B_END as int) < c.blk.len(),
    ensures
        r.0 >= 1,
        super::btsim::exec_b(is, c, mem, r.0) == Some(r.1),
        r.1.fr == c.fr,
        r.1.blk == c.blk.update(B_END as int, c.m.x[15]),
        super::btrun::regs_ok(r.1.m),
        r.1.m.pc == bail_pc() || r.1.m.pc == q + 5,
        r.1.m.pc == q + 5 ==> {
            &&& c.m.x[15] <= c.m.x[1]
            &&& r.1.m.x[2] == c.m.x[15]
            &&& r.1.m.x[11] == c.m.x[15]
            &&& forall|x: int| 0 <= x < 32 && x != 2 && x != 11 ==> #[trigger] r.1.m.x[x] == c.m.x[x]
        },
        // x1 is kept up to the landing (main's (A)).
        x1_kept(is, c, mem, r.0),
        r.1.m.x[1] == c.m.x[1],
{
    use super::btrun::{lemma_at, lemma_s, lemma_s_bc, lemma_s_cmp21, lemma_s_ldr, lemma_s_str, lemma_then};
    use super::btsim::exec_b;
    reveal(super::check::step_bt);
    let t = gmove_insns(q);
    assert(super::btrun::place(bail_pc()));
    let a = c.m.x[15];
    // add x11, x15, #0
    lemma_at(is, q, t, 0);
    lemma_s(is, c, mem, Insn::AddImm { d: 11, n: 15, imm: 0 });
    vstd::arithmetic::div_mod::lemma_small_mod(a as nat, super::check::m64() as nat);
    let c1 = exec_b(is, c, mem, 1)->0;
    assert(c1.m.x == c.m.x.update(11, a) && c1.m.pc == q + 1);
    // str x11, [B_END]
    lemma_at(is, q, t, 1);
    lemma_s_str(is, c1, mem, 11, B_END);
    let c2 = exec_b(is, c1, mem, 1)->0;
    lemma_then(is, c, c1, c2, mem, 1, 1);
    assert(c2.blk == c.blk.update(B_END as int, a));
    // ldr x2, [B_END]
    lemma_at(is, q, t, 2);
    lemma_s_ldr(is, c2, mem, 2, B_END);
    let c3 = exec_b(is, c2, mem, 1)->0;
    lemma_then(is, c, c2, c3, mem, 2, 1);
    assert(c3.m.x == c2.m.x.update(2, a));
    // cmp x2, x1; b.hi bail
    lemma_at(is, q, t, 3);
    lemma_s_cmp21(is, c3, mem);
    let c4 = exec_b(is, c3, mem, 1)->0;
    lemma_then(is, c, c3, c4, mem, 3, 1);
    lemma_at(is, q, t, 4);
    lemma_s_bc(is, c4, mem, Cond::Hi, bail_pc());
    let c5 = exec_b(is, c4, mem, 1)->0;
    lemma_then(is, c, c4, c5, mem, 4, 1);
    lemma_x1_more(is, c, mem, 1, c1);
    lemma_x1_more(is, c, mem, 2, c2);
    lemma_x1_more(is, c, mem, 3, c3);
    lemma_x1_more(is, c, mem, 4, c4);
    (5, c5)
}

/// [`crate::vm::spec_scs::scs_span`] finds an answer when every group of
/// the list is a slot pair of `slots`.
pub(crate) proof fn lemma_scs_span_some(slots: Seq<Option<int>>, gs: Seq<u32>, i: int)
    requires
        0 <= i,
        forall|j: int| 0 <= j < gs.len() ==> 2 * (#[trigger] gs[j]) + 1 < slots.len(),
    ensures
        crate::vm::spec_scs::scs_span(slots, gs, i) is Some,
    decreases gs.len() - i,
{
    if i < gs.len() {
        assert(crate::vm::spec::ref_in(slots, gs[i] as int));
        lemma_scs_span_some(slots, gs, i + 1);
    }
}

/// The second half of a scan_substring's start ([`sstart_insns`] past its
/// bounds, at `a`): the mark pushed at frame word `b` (the position, `to`
/// in x14), the position moved to `from` (x15), a call charged, the
/// restore frame of the current end pushed, the end lowered to `to`, on
/// at `next`; or the bail exit.
#[verifier::spinoff_prover]
pub(crate) proof fn lemma_sstart_pushes(
    is: Seq<Insn>,
    c: super::btsim::Bm,
    mem: super::btsim::BMem,
    l: BtLay,
    s: int,
    a: int,
    next: int,
    b: int,
) -> (r: (nat, super::btsim::Bm))
    requires
        at_code(
            is,
            a,
            push_insns(a, s, l) + (gmove_insns(a + push_len(l)) + (chg_insns(a + push_len(l) + 5, 1) + (rpush_insns(
                a + push_len(l) + 7,
                rsite(l),
                l,
            ) + sstart_tail(a + 2 * push_len(l) + 7, next)))),
        ),
        c.m.pc == a,
        super::btrun::push_pre(c, mem, l, b),
        0 <= s < 0x100,
        0 <= rsite(l) < 0x100,
        super::btrun::place(a),
        super::btrun::place(a + 2 * push_len(l) + 14),
        super::btrun::place(next),
        next != bail_pc(),
    ensures
        r.0 >= 1,
        super::btsim::exec_b(is, c, mem, r.0) == Some(r.1),
        super::btrun::regs_ok(r.1.m),
        r.1.m.pc == bail_pc() || r.1.m.pc == next,
        r.1.m.pc == next ==> {
            &&& c.m.x[15] <= c.m.x[14] <= c.m.x[1]
            &&& super::check::w32(c.m.x[8]) >= 1
            &&& r.1.m.x[8] == super::check::w32(c.m.x[8]) - 1
            &&& r.1.m.x[2] == c.m.x[15]
            &&& r.1.m.x[1] == c.m.x[14]
            &&& c.m.x[6] + 2 * fsb_l(l) <= c.m.x[7]
            &&& r.1.m.x[6] == c.m.x[6] + 2 * fsb_l(l)
            &&& r.1.blk == c.blk.update(B_END as int, c.m.x[15])
            &&& r.1.fr.len() == c.fr.len()
            &&& forall|i: int| 0 <= i < r.1.fr.len() ==> 0 <= #[trigger] r.1.fr[i] < super::check::m64()
            &&& forall|i: int|
                0 <= i < c.fr.len() && !(b <= i < b + 2 * (4 + nv(l))) ==> #[trigger] r.1.fr[i] == c.fr[i]
            &&& r.1.fr[b] == s && r.1.fr[b + 1] == c.m.x[2] && r.1.fr[b + 2] == c.m.x[14]
            &&& r.1.fr[b + 4 + nv(l)] == rsite(l) && r.1.fr[b + 4 + nv(l) + 1] == c.m.x[15] && r.1.fr[b + 4 + nv(l)
                + 2] == c.m.x[1]
            &&& forall|j: int|
                0 <= j < nv(l) ==> #[trigger] r.1.fr[b + 4 + j] == c.blk[V0 + j] && r.1.fr[b + 4 + nv(l) + 4 + j]
                    == c.blk[V0 + j]
            &&& forall|x: int|
                0 <= x < 32 && x != 1 && x != 2 && x != 6 && x != 8 && x != 11 && x != 13 && x != 16 ==> #[trigger] r.1.m.x[x]
                    == c.m.x[x]
        },
        // x1 only lowered up to the landing (main's (A)).
        x1_le(is, c, mem, r.0, c.m.x[1]),
{
    use super::btrun::lemma_then;
    use super::btsim::exec_b;
    let n1 = c.m.x[1];
    let pl = push_len(l);
    let p1 = a + pl;
    let p2 = p1 + 5;
    let p3 = p2 + 2 + pl;
    let pd = push_insns(a, s, l);
    let pe = gmove_insns(p1);
    let pf = chg_insns(p2, 1);
    let pg = rpush_insns(p2 + 2, rsite(l), l);
    let ph = sstart_tail(p3, next);
    super::btrun::lemma_snap_len(0, nv(l));
    lemma_rpush_len(p2 + 2, rsite(l), l);
    assert(pd.len() == pl);
    lemma_at_code_split(is, a, pd, pe + (pf + (pg + ph)));
    lemma_at_code_split(is, p1, pe, pf + (pg + ph));
    lemma_at_code_split(is, p2, pf, pg + ph);
    lemma_at_code_split(is, p2 + 2, pg, ph);
    assert(super::btrun::place(bail_pc()));
    let from = c.m.x[15];
    let to = c.m.x[14];
    // The mark.
    let (j4, c4) = super::btrun::lemma_push(is, c, mem, a, s, l, b);
    if c4.m.pc == bail_pc() {
        lemma_x1_kept_le(is, c, mem, j4, n1);
        return (j4, c4);
    }
    // The position moved to `from`.
    let (j5, c5) = lemma_gmove_run(is, c4, mem, p1);
    lemma_then(is, c, c4, c5, mem, j4, j5);
    lemma_x1_then(is, c, c4, mem, j4, j5);
    if c5.m.pc == bail_pc() {
        lemma_x1_kept_le(is, c, mem, j4 + j5, n1);
        return (j4 + j5, c5);
    }
    // A call charged.
    let (j6, c6) = super::btrun::lemma_charge(is, c5, mem, p2, 1);
    lemma_then(is, c, c5, c6, mem, j4 + j5, j6);
    lemma_x1_then(is, c, c5, mem, j4 + j5, j6);
    if c6.m.pc == bail_pc() {
        lemma_x1_kept_le(is, c, mem, j4 + j5 + j6, n1);
        return (j4 + j5 + j6, c6);
    }
    let n6 = j4 + j5 + j6;
    // The restore frame of the current end.
    assert(super::btrun::push_pre(c6, mem, l, b + 4 + nv(l)));
    let (j7, c7) = lemma_rpush_run(is, c6, mem, p2 + 2, rsite(l), l, b + 4 + nv(l));
    lemma_then(is, c, c6, c7, mem, n6, j7);
    lemma_x1_then(is, c, c6, mem, n6, j7);
    lemma_x1_kept_le(is, c, mem, n6 + j7, n1);
    if c7.m.pc == bail_pc() {
        return (n6 + j7, c7);
    }
    // The end lowered to `to`.
    let (j8, c8) = lemma_stail_run(is, c7, mem, p3, next);
    lemma_then(is, c, c7, c8, mem, n6 + j7, j8);
    lemma_x1_le_then(is, c, c7, mem, n6 + j7, j8, n1);
    if c8.m.pc == next {
        let h = c6.m.x[13];
        assert(c8.fr =~= super::btrun::push_fr(
            super::btrun::push_fr(c.fr, b, s, c.m.x[2], to, c.m.x[13], c.blk, nv(l)),
            b + 4 + nv(l),
            rsite(l),
            from,
            c.m.x[1],
            h,
            c.blk.update(B_END as int, from),
            nv(l),
        ));
        assert(super::btrun::regs_ok(c6.m));
        assert forall|i: int| 0 <= i < c8.fr.len() implies 0 <= #[trigger] c8.fr[i] < super::check::m64() by {
            assert(0 <= h < super::check::m64() && 0 <= c.m.x[13] < super::check::m64());
            assert(0 <= c.m.x[1] < super::check::m64() && 0 <= c.m.x[2] < super::check::m64());
        }
    }
    (n6 + j7 + j8, c8)
}

/// The run of a scan_substring's start at `q` ([`sstart_insns`]), the
/// head's charge past, from a state that can push at frame word `b`: the
/// bail exit; or no group of the list set
/// (`spec_scs::scs_span` `Some(None)`), two calls charged, to the
/// backtrack routine; or the span `(from, to)` of the first set group
/// within the floor and the current end, three calls charged, the mark
/// (the position, `to`) and the restore frame (`from`, the current end)
/// pushed, `B_END` and x2 `from`, x1 `to`, on at the next head.
#[verifier::spinoff_prover]
pub(crate) proof fn lemma_sstart_run(
    is: Seq<Insn>,
    c: super::btsim::Bm,
    mem: super::btsim::BMem,
    p: Program<u8>,
    l: BtLay,
    k: int,
    q: int,
    b: int,
    slots: Seq<Option<int>>,
) -> (r: (nat, super::btsim::Bm))
    requires
        at_code(is, q, sstart_insns(p, l, k, q)),
        c.m.pc == q,
        0 <= k,
        k + 1 < l.heads.len(),
        1 <= scs_groups(p, k).len() <= 64,
        super::btrun::push_pre(c, mem, l, b),
        0 <= l.site[k] < 0x100,
        0 <= rsite(l) < 0x100,
        super::btrun::place(q),
        super::btrun::place(q + sstart_len(l, scs_groups(p, k).len() as int)),
        super::btrun::place(l.back),
        super::btrun::place(l.heads[k + 1]),
        l.heads[k + 1] != bail_pc(),
        l.back != bail_pc(),
        // The backtrack routine and the next head lie outside the template.
        l.back < q || q + sstart_len(l, scs_groups(p, k).len() as int) <= l.back,
        l.heads[k + 1] != l.back,
        forall|j: int| 0 <= j < scs_groups(p, k).len() ==> 2 * (#[trigger] scs_groups(p, k)[j]) + 1 < slots.len(),
        V0 + slots.len() <= 0x1000,
        super::btcond::slots_in(c.blk, slots),
    ensures
        r.0 >= 1,
        super::btsim::exec_b(is, c, mem, r.0) == Some(r.1),
        super::btrun::regs_ok(r.1.m),
        r.1.m.pc == bail_pc() || r.1.m.pc == l.back || r.1.m.pc == l.heads[k + 1],
        crate::vm::spec_scs::scs_span(slots, scs_groups(p, k), 0) is Some,
        r.1.m.pc == l.back ==> {
            &&& crate::vm::spec_scs::scs_span(slots, scs_groups(p, k), 0) == Some(Option::<(int, int)>::None)
            &&& super::check::w32(c.m.x[8]) >= 2
            &&& r.1.m.x[8] == super::check::w32(c.m.x[8]) - 2
            &&& r.1.blk == c.blk
            &&& r.1.fr == c.fr
            &&& forall|x: int| 0 <= x < 32 && x != 8 && x != 11 && x != 14 && x != 15 ==> #[trigger] r.1.m.x[x] == c.m.x[x]
        },
        r.1.m.pc == l.heads[k + 1] ==> ({
            let sp = crate::vm::spec_scs::scs_span(slots, scs_groups(p, k), 0);
            let o = sp->0;
            let pr = o->0;
            let from = pr.0;
            let to = pr.1;
            &&& o is Some
            &&& c.blk[B_FLOOR as int] <= from <= to <= c.m.x[1]
            &&& super::check::w32(c.m.x[8]) >= 3
            &&& r.1.m.x[8] == super::check::w32(c.m.x[8]) - 3
            &&& r.1.m.x[2] == from
            &&& r.1.m.x[1] == to
            &&& c.m.x[6] + 2 * fsb_l(l) <= c.m.x[7]
            &&& r.1.m.x[6] == c.m.x[6] + 2 * fsb_l(l)
            &&& r.1.blk == c.blk.update(B_END as int, from)
            // The mark at frame word `b` and the restore frame above it.
            &&& r.1.fr.len() == c.fr.len()
            &&& forall|i: int| 0 <= i < r.1.fr.len() ==> 0 <= #[trigger] r.1.fr[i] < super::check::m64()
            &&& forall|i: int|
                0 <= i < c.fr.len() && !(b <= i < b + 2 * (4 + nv(l))) ==> #[trigger] r.1.fr[i] == c.fr[i]
            &&& r.1.fr[b] == l.site[k] && r.1.fr[b + 1] == c.m.x[2] && r.1.fr[b + 2] == to
            &&& r.1.fr[b + 4 + nv(l)] == rsite(l) && r.1.fr[b + 4 + nv(l) + 1] == from && r.1.fr[b + 4 + nv(l) + 2]
                == c.m.x[1]
            &&& forall|j: int|
                0 <= j < nv(l) ==> #[trigger] r.1.fr[b + 4 + j] == c.blk[V0 + j] && r.1.fr[b + 4 + nv(l) + 4 + j]
                    == c.blk[V0 + j]
            &&& forall|x: int|
                0 <= x < 32 && x != 1 && x != 2 && x != 6 && x != 8 && x != 11 && x != 13 && x != 14 && x != 15 && x
                    != 16 ==> #[trigger] r.1.m.x[x] == c.m.x[x]
        }),
        // x1 only lowered up to the landing (main's (A)).
        x1_le(is, c, mem, r.0, c.m.x[1]),
{
    use super::btrun::lemma_then;
    use super::btsim::exec_b;
    reveal(sstart_insns);
    let gs = scs_groups(p, k);
    let m = gs.len() as int;
    let pl = push_len(l);
    let y = q + 2 + 6 * m;
    let p1 = y + 8 + pl;
    let p2 = p1 + 5;
    let p3 = p2 + 2 + pl;
    let next = l.heads[k + 1];
    let pa = chg_insns(q, 2);
    let pb = clist_insns(q + 2, gs, 0, y, l.back);
    let pc_ = sstart_mid(y);
    let pd = push_insns(y + 8, l.site[k], l);
    let pe = gmove_insns(p1);
    let pf = chg_insns(p2, 1);
    let pg = rpush_insns(p2 + 2, rsite(l), l);
    let ph = sstart_tail(p3, next);
    lemma_clist_len(q + 2, gs, 0, y, l.back);
    super::btrun::lemma_snap_len(0, nv(l));
    lemma_rpush_len(p2 + 2, rsite(l), l);
    assert(pd.len() == pl);
    assert(sstart_insns(p, l, k, q) == pa + pb + pc_ + pd + pe + pf + pg + ph);
    assert(pa + pb + pc_ + pd + pe + pf + pg + ph == pa + (pb + (pc_ + (pd + (pe + (pf + (pg + ph)))))));
    lemma_at_code_split(is, q, pa, pb + (pc_ + (pd + (pe + (pf + (pg + ph))))));
    lemma_at_code_split(is, q + 2, pb, pc_ + (pd + (pe + (pf + (pg + ph)))));
    lemma_at_code_split(is, y, pc_, pd + (pe + (pf + (pg + ph))));
    lemma_at_code_split(is, y + 8, pd, pe + (pf + (pg + ph)));
    lemma_at_code_split(is, p1, pe, pf + (pg + ph));
    lemma_at_code_split(is, p2, pf, pg + ph);
    lemma_at_code_split(is, p2 + 2, pg, ph);
    assert(super::btrun::place(bail_pc()));
    // Two calls charged.
    let n1 = c.m.x[1];
    let (j1, c1) = super::btrun::lemma_charge(is, c, mem, q, 2);
    if c1.m.pc == bail_pc() {
        lemma_scs_span_some(slots, gs, 0);
        lemma_x1_kept_le(is, c, mem, j1, n1);
        return (j1, c1);
    }
    // The list: the first set group's span, or none to the backtrack routine.
    assert(super::btcond::slots_in(c1.blk, slots));
    let (j2, c2) = lemma_sclist(is, c1, mem, q + 2, gs, 0, y, l.back, slots);
    lemma_then(is, c, c1, c2, mem, j1, j2);
    lemma_x1_then(is, c, c1, mem, j1, j2);
    lemma_x1_kept_le(is, c, mem, j1 + j2, n1);
    if c2.m.pc == l.back {
        assert(forall|x: int| 0 <= x < 32 && x != 8 && x != 11 && x != 14 && x != 15 ==> #[trigger] c2.m.x[x] == c.m.x[x]);
        return (j1 + j2, c2);
    }
    let o = crate::vm::spec_scs::scs_span(slots, gs, 0)->0;
    let (from, to) = o->0;
    assert(c2.m.x[15] == from && c2.m.x[14] == to);
    // The bounds.
    let (j3, c3) = lemma_smid_run(is, c2, mem, y);
    lemma_then(is, c, c2, c3, mem, j1 + j2, j3);
    lemma_x1_then(is, c, c2, mem, j1 + j2, j3);
    lemma_x1_kept_le(is, c, mem, j1 + j2 + j3, n1);
    if c3.m.pc == bail_pc() {
        return (j1 + j2 + j3, c3);
    }
    // The mark, the position, a call, the restore frame and the end.
    assert(super::btrun::push_pre(c3, mem, l, b));
    let (j4, c8) = lemma_sstart_pushes(is, c3, mem, l, l.site[k], y + 8, next, b);
    lemma_then(is, c, c3, c8, mem, j1 + j2 + j3, j4);
    lemma_x1_le_then(is, c, c3, mem, j1 + j2 + j3, j4, n1);
    if c8.m.pc == next {
        vstd::arithmetic::div_mod::lemma_small_mod(c3.m.x[8] as nat, 0x1_0000_0000nat);
        assert(c3.m.x[15] == from && c3.m.x[14] == to);
        assert(c3.m.x[2] == c.m.x[2] && c3.m.x[1] == c.m.x[1] && c3.m.x[6] == c.m.x[6] && c3.m.x[7] == c.m.x[7]);
        assert(c3.blk == c.blk && c3.fr == c.fr);
    }
    (j1 + j2 + j3 + j4, c8)
}

/// The tests of the groups `gs[i..]` from `a` (`btsim::clist_insns`, as
/// `btcond::lemma_clist`), for a scan_substring's list: the first set
/// group's span ([`crate::vm::spec_scs::scs_span`]) in x15 and x14 at
/// `yes`, none set to `no`.
#[verifier::spinoff_prover]
pub(crate) proof fn lemma_sclist(
    is: Seq<Insn>,
    c: super::btsim::Bm,
    mem: super::btsim::BMem,
    a: int,
    gs: Seq<u32>,
    i: int,
    yes: int,
    no: int,
    slots: Seq<Option<int>>,
) -> (r: (nat, super::btsim::Bm))
    requires
        at_code(is, a, clist_insns(a, gs, i, yes, no)),
        c.m.pc == a,
        super::btrun::regs_ok(c.m),
        0 <= a,
        0 <= i < gs.len(),
        yes == a + 6 * (gs.len() - i),
        super::btrun::place(yes),
        super::btrun::place(no),
        forall|j: int| 0 <= j < gs.len() ==> 2 * (#[trigger] gs[j]) + 1 < slots.len(),
        V0 + slots.len() <= 0x1000,
        super::btcond::slots_in(c.blk, slots),
    ensures
        r.0 >= 1,
        super::btsim::exec_b(is, c, mem, r.0) == Some(r.1),
        super::btcond::kept_cond(r.1, c),
        crate::vm::spec_scs::scs_span(slots, gs, i) is Some,
        crate::vm::spec_scs::scs_span(slots, gs, i) == Some(Option::<(int, int)>::None) ==> r.1.m.pc == no,
        crate::vm::spec_scs::scs_span(slots, gs, i) matches Some(Some((b, e))) ==> r.1.m.pc == yes && r.1.m.x[15] == b
            && r.1.m.x[14] == e,
        // x1 is kept up to the landing (main's (A)).
        x1_kept(is, c, mem, r.0),
    decreases gs.len() - i,
{
    let g = gs[i] as int;
    let last = i == gs.len() - 1;
    let head = super::btsim::cgrp_insns(a, g, last, yes, no);
    let rest = clist_insns(a + 6, gs, i + 1, yes, no);
    assert(clist_insns(a, gs, i, yes, no) == head + rest);
    lemma_at_code_split(is, a, head, rest);
    assert(head.len() == 6);
    assert(2 * g + 1 < slots.len());
    assert(crate::vm::spec::ref_in(slots, g));
    let (j, d) = super::btcond::lemma_cgrp(is, c, mem, a, g, last, yes, no, slots);
    if crate::vm::spec::group_set_c(slots, g) == Some(true) {
        assert(c.blk[V0 + 2 * g] == super::btrun::enc_slot(slots[2 * g]));
        assert(c.blk[V0 + (2 * g + 1)] == super::btrun::enc_slot(slots[2 * g + 1]));
        assert(crate::vm::spec::ref_span_c(slots, g) is Some);
        return (j, d);
    }
    assert(crate::vm::spec::ref_span_c(slots, g) is None);
    if last {
        assert(crate::vm::spec_scs::scs_span(slots, gs, i + 1) == Some(Option::<(int, int)>::None));
        return (j, d);
    }
    assert(d.m.pc == a + 6);
    let (j2, d2) = lemma_sclist(is, d, mem, a + 6, gs, i + 1, yes, no, slots);
    super::btrun::lemma_then(is, c, d, d2, mem, j, j2);
    lemma_x1_then(is, c, d, mem, j, j2);
    assert forall|r: int| 0 <= r < 32 && r != 11 && r != 14 && r != 15 implies #[trigger] d2.m.x[r] == c.m.x[r] by {
        assert(d2.m.x[r] == d.m.x[r]);
    }
    (j + j2, d2)
}

/// Backtracking onto a scan_substring's mark (BT-scs, JS3'): its
/// `LookStart`'s resume (`btsim::mark_res_insns`, a positive
/// lookaround's: a step of its own, then on backtracking), as
/// `spec::vm_back_cs` pops it and backtracks on.
pub(crate) proof fn lemma_scs_mark_resume(
    is: Seq<Insn>,
    mem: super::btsim::BMem,
    p: Program<u8>,
    l: BtLay,
    v: crate::vm::spec::AttemptView<u8>,
    d: super::btsim::Bm,
    rest: Seq<ChoiceC>,
    y: Config,
    kind: crate::vm::spec::MarkKind,
    f: nat,
) -> (w: super::btnative::Way)
    requires
        super::btsim::bt_code(is, p, l),
        super::btnative::rel_core(d, mem, p, l, v, rest),
        super::btrun::regs_ok(d.m),
        0 <= y.pc < p.insts@.len(),
        scs_mark(p, l, y.pc),
        // The mark's kind as `btnative::frame_enc` gives it.
        (kind is Atomic) == (p.insts@[y.pc] is AtomicStart),
        0 <= l.site[y.pc] < super::btsim::nsites(l),
        d.m.pc == l.res[l.site[y.pc]],
        at_code(is, l.res[l.site[y.pc]], super::btsim::resume_insns(p, l, y.pc)),
        super::check::w32(d.m.x[8]) <= f,
    ensures
        super::btnative::way_ok(is, mem, p, l, v, d, w, super::btnative::back_t(p, l, v, mem, rest.push(ChoiceC::Mark(y, kind)), f)),
        // x1 kept up to the landing (main's (A)).
        x1_kept(is, d, mem, w.j),
        // BT-scs-u part b: it lands below the mark with one less, so the
        // reads there give those of backtracking onto it
        // (`btutf_scs::lemma_scs_mark_back`).
        !(w.nx is Bail) ==> f >= 1 && w.nx == super::btnative::Nx::Back(rest, (f - 1) as nat),
        l.bail ==> super::btnative::way_reads(p, v, w, super::btutf::reads_back(p, v, rest.push(ChoiceC::Mark(y, kind)), f)),
{
    use super::btnative::{Nx, Way, at_back};
    reveal(scs_mark);
    assert(kind is Look);
    let k = y.pc;
    let q = l.res[l.site[k]];
    let st = rest.push(ChoiceC::Mark(y, kind));
    crate::vm::spec_csm::lemma_back_csm_unfold(p, l.ctx, v, mem.last, st, f);
    assert(st.drop_last() =~= rest);
    assert(st.last() == ChoiceC::Mark(y, kind));
    crate::vm::spec_scs::lemma_cs_view(p, v, st.last());
    assert(!crate::vm::spec::mark_neg(p, y, kind));
    assert(!crate::vm::spec::look_c_at(p, y.pc));
    assert(!crate::vm::spec::mark_cond(p, y, kind));
    reveal(super::btsim::resume_insns);
    let r = super::btsim::resume_insns(p, l, k);
    assert(r == super::btsim::mark_res_insns(p, l, k, q));
    assert(super::btsim::bt_code_u(is, p, l));
    assert(super::btrun::place(q));
    let ch = chg_insns(q, 1);
    let tl = seq![b_to(q + 2, l.back)];
    assert(r == ch + tl);
    lemma_at_code_split(is, q, ch, tl);
    let (j1, d1) = super::btrun::lemma_charge(is, d, mem, q, 1);
    if d1.m.pc == bail_pc() {
        return Way { j: j1, e: d1, nx: Nx::Bail };
    }
    super::btrun::lemma_at(is, q + 2, tl, 0);
    super::btrun::lemma_s_b(is, d1, mem, l.back);
    let e = super::btsim::exec_b(is, d1, mem, 1)->0;
    super::btrun::lemma_then(is, d, d1, e, mem, j1, 1);
    lemma_x1_more(is, d, mem, j1, d1);
    let f1 = (f - 1) as nat;
    assert(f >= 1);
    vstd::arithmetic::div_mod::lemma_small_mod(d1.m.x[8] as nat, 0x1_0000_0000nat);
    assert(at_back(e, mem, p, l, v, rest, f1));
    if super::btutf::reads_back(p, v, rest, f1) {
        super::btutf_scs::lemma_scs_mark_back(p, v, rest, y, kind, f);
    }
    Way { j: j1 + 1, e, nx: Nx::Back(rest, f1) }
}

/// Where a scan_substring's step (`spec_scs::scs_step`) from `cfg` over
/// `st` with fuel `f` goes, as the native code's way stands for it
/// (`btnative::Nx`, BT-scs-u part b): past the step's fuel
/// (`spec_scs::scs_cost`), the head at the view it leaves in force
/// (`btnative::Nx::HeadV`) or backtracking; nowhere (`Bail`) where the
/// step is `Stuck` or the fuel short. The read set at the step asks the
/// reads there ([`lemma_scs_nx_reads`]), as `btvlbu::vlb_nx` does for a
/// variable-length lookbehind.
pub(crate) open spec fn scs_nx(
    p: Program<u8>,
    v: crate::vm::spec::AttemptView<u8>,
    cfg: Config,
    st: Seq<ChoiceC>,
    f: nat,
) -> super::btnative::Nx {
    let cost = crate::vm::spec_scs::scs_cost(p, cfg);
    if f >= cost {
        match crate::vm::spec_scs::scs_step(p, v, cfg, st) {
            crate::vm::spec_scs::ScsNext::Go(w, n, s) => super::btnative::Nx::HeadV(w, n, s, (f - cost) as nat),
            crate::vm::spec_scs::ScsNext::Back(s) => super::btnative::Nx::Back(s, (f - cost) as nat),
            crate::vm::spec_scs::ScsNext::Stuck => super::btnative::Nx::Bail,
        }
    } else {
        super::btnative::Nx::Bail
    }
}

/// The read set at a scan_substring's `LookStart` or `LookEnd` (BT-scs-u
/// part b): where [`scs_nx`] does not bail, the reads of where it lands
/// give `btutf::reads_ascii` at `cfg` (`btutf_scs::lemma_scs_reads`).
pub(crate) proof fn lemma_scs_nx_reads(
    p: Program<u8>,
    v: crate::vm::spec::AttemptView<u8>,
    cfg: Config,
    st: Seq<ChoiceC>,
    f: nat,
)
    requires
        crate::vm::spec_scs::scs_prog(p),
        0 <= cfg.pc < p.insts@.len(),
        crate::vm::spec_scs::scs_at(p, cfg.pc) || p.insts@[cfg.pc] is LookEnd,
        !(scs_nx(p, v, cfg, st, f) is Bail),
        super::btnative::nx_reads(p, v, scs_nx(p, v, cfg, st, f)),
    ensures
        super::btutf::reads_ascii(p, v, cfg, st, f),
{
    super::btutf_scs::lemma_scs_reads(p, v, cfg, st, f);
}

/// A scan_substring's start as a step of the relation (BT-scs, JS3'), from
/// `d` past its head's charge at `q` (one call of the step's prepaid): the
/// bail exit; the backtrack routine at `v` when no group of its list is
/// set; or the next head at the view cut at the span's end
/// (`spec_scs::cut_scs`, `btnative::Nx::HeadV`), with its mark and the
/// restore frame of the current end pushed, as `spec_scs::scs_step`
/// says.
///
/// Premises for the run invariant and the layout still to come
/// (bt-scs-view-plan): no `NOTEOL` in the call's word (Q2 (a)), the next
/// head charging (`pend(l, k + 1) == 0`), and the layout's sites. The
/// view's bits and the attempt's end are `rel_core`'s ([`vs_inv`]).
pub(crate) proof fn lemma_sstart_step(
    is: Seq<Insn>,
    mem: super::btsim::BMem,
    p: Program<u8>,
    l: BtLay,
    v: crate::vm::spec::AttemptView<u8>,
    d: super::btsim::Bm,
    cfg: Config,
    st: Seq<ChoiceC>,
    f: nat,
    q: int,
) -> (w: super::btnative::Way)
    requires
        at_code(is, q, sstart_insns(p, l, cfg.pc, q)),
        d.m.pc == q,
        super::btnative::rel_core(d, mem, p, l, v, st),
        d.m.x[2] == cfg.pos,
        0 <= cfg.pos <= v.s.len(),
        super::btrun::vars_enc(d.blk, l, cfg),
        super::check::w32(d.m.x[8]) + 1 <= f,
        crate::vm::spec_scs::scs_prog(p),
        crate::vm::spec::no_mark(p),
        crate::vm::spec_scs::scs_at(p, cfg.pc),
        0 <= crate::vm::spec_scs::scs_list(p, cfg.pc) < p.lists@.len(),
        1 <= scs_groups(p, cfg.pc).len() <= 64,
        forall|j: int|
            0 <= j < scs_groups(p, cfg.pc).len() ==> 2 * (#[trigger] scs_groups(p, cfg.pc)[j]) + 1 < cfg.slots.len(),
        V0 + l.nslots <= 0x1000,
        // The layout (no mark's words, `btsim::bt_code_u`'s).
        l.scs,
        l.napl,
        !l.mark,
        1 <= nv(l),
        0 <= l.fb < 0x1000,
        rsite_ok(p, l),
        rsite(l) < 0x100,
        0 <= l.site[cfg.pc] < super::btsim::nsites(l),
        l.site[cfg.pc] < 0x100,
        l.sitek[l.site[cfg.pc]] == cfg.pc,
        cfg.pc + 1 < p.insts@.len(),
        cfg.pc + 1 < l.heads.len(),
        super::btnative::pend(l, cfg.pc + 1) == 0,
        super::btrun::place(q),
        super::btrun::place(q + sstart_len(l, scs_groups(p, cfg.pc).len() as int)),
        super::btrun::place(l.back),
        super::btrun::place(l.heads[cfg.pc + 1]),
        l.heads[cfg.pc + 1] != bail_pc(),
        l.back != bail_pc(),
        l.back < q || q + sstart_len(l, scs_groups(p, cfg.pc).len() as int) <= l.back,
        l.heads[cfg.pc + 1] != l.back,
        // The call's NOTEOL off (the run invariant's).
        d.blk[super::btenc::B_NOTEOL as int] == 0,
    ensures
        super::btnative::way_ok(is, mem, p, l, v, d, w, super::btnative::run_t(p, l, v, mem, cfg, st, f)),
        // x1 only lowered up to the landing (main's (A)).
        x1_le(is, d, mem, w.j, d.m.x[1]),
        // BT-scs-u part b: where it lands ([`scs_nx`]).
        !(w.nx is Bail) ==> w.nx == scs_nx(p, v, cfg, st, f),
{
    use super::btnative::{Nx, Way};
    // Q4: the stack's restore markers and the view's bits, `rel_core`'s:
    // the marker this start pushes has NOTEOL off and, outside a scanned
    // group, the whole subject; the view's end is within the attempt's.
    lemma_rs_inv_rel(l, v, st);
    lemma_vs_inv_at(l, v);
    super::btnative::lemma_prefix_at(v.s, v.whole);
    let k = cfg.pc;
    let gs = scs_groups(p, k);
    let slots = cfg.slots;
    let fw = 4 + nv(l);
    let b = st.len() * fw;
    super::btnative::lemma_fw(l, st.len() as int);
    assert(super::btcond::slots_in(d.blk, slots)) by {
        assert forall|j: int| 0 <= j < slots.len() implies #[trigger] d.blk[V0 + j] == super::btrun::enc_slot(slots[j]) by {}
    }
    assert(super::btrun::push_pre(d, mem, l, b));
    let (j, e) = lemma_sstart_run(is, d, mem, p, l, k, q, b, slots);
    if e.m.pc == bail_pc() {
        return Way { j, e, nx: Nx::Bail };
    }
    // The state model's step.
    let lst = crate::vm::spec_scs::scs_list(p, k);
    assert(gs == p.lists@[lst]@);
    assert(crate::vm::spec_scs::scs_span_at(p, cfg) == crate::vm::spec_scs::scs_span(slots, gs, 0));
    assert(f >= 3);
    crate::vm::spec_scs::lemma_run_csm_scs(p, l.ctx, v, mem.last, cfg, st, f);
    crate::vm::spec_scs::lemma_scs_look_start(p, v, cfg, st);
    let f3 = (f - 3) as nat;
    vstd::arithmetic::div_mod::lemma_small_mod(e.m.x[8] as nat, 0x1_0000_0000nat);
    if e.m.pc == l.back {
        // No group set: backtrack.
        assert(crate::vm::spec_scs::scs_step(p, v, cfg, st) == crate::vm::spec_scs::ScsNext::<u8>::Back(st));
        assert(super::btnative::rel_core(e, mem, p, l, v, st));
        assert(super::btnative::at_back(e, mem, p, l, v, st, f3));
        return Way { j, e, nx: Nx::Back(st, f3) };
    }
    // The span `(from, to)`: on at the view cut at `to`.
    let o = crate::vm::spec_scs::scs_span(slots, gs, 0)->0;
    let (from, to) = o->0;
    super::btnative::lemma_prefix_at(v.s, v.whole);
    let w2 = crate::vm::spec_scs::cut_scs(v, to);
    let n = crate::vm::spec::moved(cfg, k + 1, from);
    let mk = ChoiceC::Mark(cfg, crate::vm::spec::MarkKind::Look);
    let rm = crate::vm::spec_scs::restore_mark(cfg, v.s.len() as int, v.noteol, v.in_scs);
    let st1 = st.push(mk);
    let st2 = st1.push(rm);
    assert(crate::vm::spec_scs::scs_step(p, v, cfg, st) == crate::vm::spec_scs::ScsNext::Go(w2, n, st2));
    // The frames: the mark, then the restore frame.
    reveal(scs_mark);
    super::btnative::lemma_enc_words(d.blk, l, cfg);
    let x2 = crate::vm::spec::snap(rm);
    super::btnative::lemma_moved_vars(d.blk, l, cfg, x2.pc, x2.pos);
    assert(x2 == crate::vm::spec::moved(cfg, crate::vm::spec_scs::rs_pc(v.noteol, v.in_scs), v.s.len() as int));
    assert(fsb_l(l) == 8 * fw);
    assert(d.m.x[6] == mem.frames + 8 * b);
    assert(8 * (b + 2 * fw) <= 8 * e.fr.len());
    assert(b + 2 * fw <= e.fr.len());
    assert forall|j: int| 0 <= j < nv(l) implies #[trigger] e.fr[b + 4 + j] == super::btnative::var_word(l, cfg, j) && e.fr[b
        + fw + 4 + j] == super::btnative::var_word(l, x2, j) by {
        assert(d.blk[V0 + j] == super::btnative::var_word(l, cfg, j));
        assert(x2.slots == cfg.slots && x2.regs == cfg.regs && x2.start == cfg.start && x2.mark == cfg.mark);
        assert(super::btnative::var_word(l, x2, j) == super::btnative::var_word(l, cfg, j));
        assert(e.fr[b + 4 + j] == d.blk[V0 + j]);
        assert(e.fr[b + 4 + nv(l) + 4 + j] == d.blk[V0 + j]);
        assert(b + 4 + nv(l) + 4 + j == b + fw + 4 + j);
    }
    assert(!crate::vm::spec_napl::is_closed(mk));
    assert(!crate::vm::spec_scs::is_restore(mk));
    assert(super::btnative::frame_enc(e.fr, b, p, l, mk));
    super::btnative::lemma_stack_push(d.fr, e.fr, p, l, st, mk);
    crate::vm::spec_scs::lemma_back_restore(v, cfg, v.s.len() as int, v.noteol, v.in_scs);
    assert(st1.len() * fw == b + fw) by (nonlinear_arith)
        requires
            st1.len() == st.len() + 1,
            b == st.len() * fw,
    ;
    assert(e.fr[b + 4 + nv(l)] == rsite(l) && e.fr[b + 4 + nv(l) + 1] == from && e.fr[b + 4 + nv(l) + 2] == d.m.x[1]);
    assert(x2.pos == v.s.len() && d.m.x[1] == v.s.len());
    assert(crate::vm::spec_scs::restore_pc(x2.pc));
    assert(!crate::vm::spec_napl::is_closed(rm));
    assert(rs_fr(l, rm));
    assert(rs_enc(e.fr, b + fw, p, l, x2));
    assert(super::btnative::vars_fit(l, x2));
    assert(0 <= rsite(l) < super::btsim::nsites(l));
    assert forall|j: int| 0 <= j < nv(l) implies #[trigger] e.fr[(b + fw) + 4 + j] == super::btnative::var_word(l, x2, j) by {
        assert(e.fr[b + 4 + j] == super::btnative::var_word(l, cfg, j));
        assert(e.fr[b + fw + 4 + j] == super::btnative::var_word(l, x2, j));
    }
    assert(super::btnative::frame_enc(e.fr, b + fw, p, l, rm));
    assert(super::btnative::frame_enc(e.fr, st1.len() * fw, p, l, rm));
    super::btnative::lemma_stack_push(e.fr, e.fr, p, l, st1, rm);
    // The relation at the cut view.
    let m2 = super::btnative::vmem(mem, w2);
    reveal(super::btnative::prefix_of);
    assert(super::btnative::prefix_of(w2.s, w2.whole));
    assert(super::btrun::call_words(e.blk, w2));
    assert(super::btrun::regs_ok(e.m));
    assert(m2.subj == w2.s && e.m.x[1] == w2.s.len() && w2.true_end == w2.s.len());
    assert(w2.s.len() < 0x8000_0000_0000_0000 && w2.s.len() < usize::MAX);
    assert(m2.cls == l.cls && m2.fold == l.fold && e.m.x[4] == m2.frames);
    assert(st2.len() * fw == b + 2 * fw) by (nonlinear_arith)
        requires
            st2.len() == st.len() + 2,
            b == st.len() * fw,
    ;
    assert(e.m.x[6] == m2.frames + 8 * (st2.len() * super::btnative::fw_l(l)));
    assert(e.m.x[6] <= e.m.x[7] && e.m.x[7] + 0x10000 < super::check::m64());
    assert(8 * e.fr.len() >= e.m.x[7] - m2.frames);
    assert(forall|i: int| 0 <= i < e.blk.len() ==> 0 <= #[trigger] e.blk[i] < super::check::m64());
    assert(super::btrun::data_in(e.blk, l));
    assert(super::btnative::stack_enc(e.fr, p, l, st2));
    assert(e.blk[super::btenc::B_AT as int] == m2.at && e.blk[super::btenc::B_HI as int] == m2.hi);
    assert(super::check::w32(e.m.x[8]) <= m2.k);
    // Q4: the mark is no restore marker; the restore marker has NOTEOL off
    // and, outside a scanned group, the whole subject's length.
    if l.scs {
        lemma_rs_ok_push(st, v.whole.len() as int, mk);
        lemma_rs_ok_push(st1, v.whole.len() as int, rm);
    }
    assert(w2.whole == v.whole);
    lemma_rs_inv_rel(l, w2, st2);
    lemma_vs_inv_cut(l, v, to);
    // BT-link S2: no recursion beside a scan_substring.
    assert(!l.rec) by {
        reveal(crate::vm::spec_scs::scs_prog);
    }
    assert(super::btnative::rel_core(e, m2, p, l, w2, st2));
    assert(super::btrun::vars_enc(e.blk, l, n));
    assert(super::btnative::at_head(e, m2, p, l, w2, n, st2, f3));
    reveal(super::btnative::lands_view);
    Way { j, e, nx: Nx::HeadV(w2, n, st2, f3) }
}

/// The restore markers of `st` (BT-scs, Q4 (a); main's 17:40Z answer):
/// none puts back `NOTEOL` (a call with `NOTEOL` off, Q2 (a)), and one
/// that puts back a view outside a scanned group puts back the whole
/// subject, of length `len`. The relation carries it under `l.scs`; the
/// pushes and pops keep it ([`lemma_rs_ok_push`], [`lemma_rs_ok_drop`]).
pub(crate) open spec fn rs_ok(st: Seq<ChoiceC>, len: int) -> bool {
    forall|i: int|
        0 <= i < st.len() && #[trigger] crate::vm::spec_scs::is_restore(st[i]) ==> {
            let x = crate::vm::spec::snap(st[i]);
            &&& !(x.pc == -3 || x.pc == -5)
            &&& !(x.pc < -3) ==> x.pos == len
        }
}

/// The relation's BT-scs conjunct (Q4 (a)): under `l.scs`, the stack's
/// restore markers are [`rs_ok`] for the view's whole subject: what
/// `btnative::rel_core`'s [`rs_inv`] says ([`lemma_rs_inv_rel`]), open.
pub(crate) open spec fn scs_rel(l: BtLay, v: crate::vm::spec::AttemptView<u8>, st: Seq<ChoiceC>) -> bool {
    l.scs ==> rs_ok(st, v.whole.len() as int)
}

/// [`rs_ok`] of the top restore marker.
pub(crate) proof fn lemma_rs_ok_top(st: Seq<ChoiceC>, len: int)
    requires
        rs_ok(st, len),
        st.len() > 0,
        crate::vm::spec_scs::is_restore(st.last()),
    ensures
        ({
            let x = crate::vm::spec::snap(st.last());
            &&& !(x.pc == -3 || x.pc == -5)
            &&& !(x.pc < -3) ==> x.pos == len
        }),
{
    assert(st.last() == st[st.len() - 1]);
}

/// [`rs_ok`] is kept by a push of a choice point that is no restore
/// marker, or of one with the bits it asks.
pub(crate) proof fn lemma_rs_ok_push(st: Seq<ChoiceC>, len: int, ch: ChoiceC)
    requires
        rs_ok(st, len),
        crate::vm::spec_scs::is_restore(ch) ==> {
            let x = crate::vm::spec::snap(ch);
            &&& !(x.pc == -3 || x.pc == -5)
            &&& !(x.pc < -3) ==> x.pos == len
        },
    ensures
        rs_ok(st.push(ch), len),
{
    let s2 = st.push(ch);
    assert forall|i: int| 0 <= i < s2.len() && #[trigger] crate::vm::spec_scs::is_restore(s2[i]) implies ({
        let x = crate::vm::spec::snap(s2[i]);
        &&& !(x.pc == -3 || x.pc == -5)
        &&& !(x.pc < -3) ==> x.pos == len
    }) by {
        if i < st.len() {
            assert(s2[i] == st[i]);
        }
    }
}

/// [`rs_ok`] holds of every prefix of the stack: a pop, a cut.
pub(crate) proof fn lemma_rs_ok_prefix(st: Seq<ChoiceC>, len: int, j: int)
    requires
        rs_ok(st, len),
        0 <= j <= st.len(),
    ensures
        rs_ok(st.subrange(0, j), len),
{
    let s2 = st.subrange(0, j);
    assert forall|i: int| 0 <= i < s2.len() && #[trigger] crate::vm::spec_scs::is_restore(s2[i]) implies ({
        let x = crate::vm::spec::snap(s2[i]);
        &&& !(x.pc == -3 || x.pc == -5)
        &&& !(x.pc < -3) ==> x.pos == len
    }) by {
        assert(s2[i] == st[i]);
    }
}

/// The relation's BT-scs conjunct inside `btnative::rel_core` (Q4 (a),
/// carried as main's 21:10Z answer (B)): [`scs_rel`] over the stack and
/// the whole subject's length. Opaque, so that a step lemma that keeps
/// the stack keeps it for nothing, and one that pushes or cuts keeps it
/// with one call ([`lemma_rs_inv_push`], [`lemma_rs_inv_prefix`],
/// [`lemma_rs_inv_pop`]); a run's empty stack starts it
/// ([`lemma_rs_inv_empty`]).
#[verifier::opaque]
pub(crate) open spec fn rs_inv(l: BtLay, st: Seq<ChoiceC>, len: int) -> bool {
    l.scs ==> rs_ok(st, len)
}

/// [`rs_inv`] is [`scs_rel`].
pub(crate) proof fn lemma_rs_inv_rel(l: BtLay, v: crate::vm::spec::AttemptView<u8>, st: Seq<ChoiceC>)
    ensures
        rs_inv(l, st, v.whole.len() as int) == scs_rel(l, v, st),
{
    reveal(rs_inv);
}

/// [`rs_inv`] of the empty stack.
pub(crate) proof fn lemma_rs_inv_empty(l: BtLay, len: int)
    ensures
        rs_inv(l, Seq::<ChoiceC>::empty(), len),
{
    reveal(rs_inv);
}

/// [`rs_inv`] kept by a push of a choice point that is no restore marker.
pub(crate) proof fn lemma_rs_inv_push(l: BtLay, st: Seq<ChoiceC>, len: int, ch: ChoiceC)
    requires
        rs_inv(l, st, len),
        !crate::vm::spec_scs::is_restore(ch),
    ensures
        rs_inv(l, st.push(ch), len),
{
    reveal(rs_inv);
    if l.scs {
        lemma_rs_ok_push(st, len, ch);
    }
}

/// [`rs_inv`] kept by a cut of the stack to its first `j` choice points.
pub(crate) proof fn lemma_rs_inv_prefix(l: BtLay, st: Seq<ChoiceC>, len: int, j: int)
    requires
        rs_inv(l, st, len),
        0 <= j <= st.len(),
    ensures
        rs_inv(l, st.subrange(0, j), len),
{
    reveal(rs_inv);
    if l.scs {
        lemma_rs_ok_prefix(st, len, j);
    }
}

/// [`rs_inv`] kept by a pop of the top choice point.
pub(crate) proof fn lemma_rs_inv_pop(l: BtLay, rest: Seq<ChoiceC>, len: int, top: ChoiceC)
    requires
        rs_inv(l, rest.push(top), len),
    ensures
        rs_inv(l, rest, len),
{
    lemma_rs_inv_prefix(l, rest.push(top), len, rest.len() as int);
    assert(rest.push(top).subrange(0, rest.len() as int) =~= rest);
}

/// The relation's other BT-scs conjunct inside `btnative::rel_core`:
/// under `l.scs`, the view in force has `NOTEOL` off (Q2 (a): a call
/// with it off, and the views a scan_substring narrows to or puts back,
/// [`rs_ok`]), outside a scanned group it is the whole subject, and the
/// attempt's end is at least the whole subject's (so at least the view's,
/// `spec_scs::scs_step`'s bound). Opaque and over the view only, so that
/// a step that stays at its view keeps it for nothing; this module's
/// steps that change the view show it at the new one ([`lemma_vs_inv_cut`],
/// [`lemma_vs_inv_back`]).
#[verifier::opaque]
pub(crate) open spec fn vs_inv(l: BtLay, v: crate::vm::spec::AttemptView<u8>) -> bool {
    l.scs ==> !v.noteol && (!v.in_scs ==> v.whole == v.s) && v.whole.len() <= v.end
}

/// [`vs_inv`] of a layout without the flag.
pub(crate) proof fn lemma_vs_inv_none(l: BtLay, v: crate::vm::spec::AttemptView<u8>)
    requires
        !l.scs,
    ensures
        vs_inv(l, v),
{
    reveal(vs_inv);
}

/// [`vs_inv`]'s facts under the flag.
pub(crate) proof fn lemma_vs_inv_at(l: BtLay, v: crate::vm::spec::AttemptView<u8>)
    requires
        vs_inv(l, v),
        l.scs,
    ensures
        !v.noteol,
        !v.in_scs ==> v.whole == v.s,
        v.whole.len() <= v.end,
{
    reveal(vs_inv);
}

/// [`vs_inv`] at the view a scan_substring's start cuts to
/// (`spec_scs::cut_scs`): `NOTEOL` off, inside a scanned group, the same
/// whole subject and end.
pub(crate) proof fn lemma_vs_inv_cut(l: BtLay, v: crate::vm::spec::AttemptView<u8>, to: int)
    requires
        vs_inv(l, v),
    ensures
        vs_inv(l, crate::vm::spec_scs::cut_scs(v, to)),
{
    reveal(vs_inv);
}

/// [`vs_inv`] at a view with `NOTEOL` off, the same whole subject and end
/// as `v`'s, that is the whole subject outside a scanned group: the views
/// a restore marker puts back ([`rs_ok`]).
pub(crate) proof fn lemma_vs_inv_back(l: BtLay, v: crate::vm::spec::AttemptView<u8>, w: crate::vm::spec::AttemptView<u8>)
    requires
        vs_inv(l, v),
        !w.noteol,
        w.whole == v.whole,
        w.end == v.end,
        !w.in_scs ==> w.whole == w.s,
    ensures
        vs_inv(l, w),
{
    reveal(vs_inv);
}

/// [`rs_inv`] kept by dropping the top choice point.
pub(crate) proof fn lemma_rs_inv_drop(l: BtLay, st: Seq<ChoiceC>, len: int)
    requires
        rs_inv(l, st, len),
        st.len() >= 1,
    ensures
        rs_inv(l, st.drop_last(), len),
{
    lemma_rs_inv_prefix(l, st, len, st.len() - 1);
    assert(st.subrange(0, st.len() - 1) =~= st.drop_last());
}

/// The first words of a scan_substring's end ([`send_insns`] at `q`,
/// past its head's charge): a call charged, then the restore frame of
/// the scanned view pushed at frame word `b` ([`rpush_insns`]: its end
/// x1, its position x2), on at the scan's first word, or the bail exit.
/// The end's step lemma runs btnapl's scan
/// (`btnapl::lemma_nscan`) from there over the stack with the restore
/// marker on it ([`lemma_send_view`]).
pub(crate) proof fn lemma_send_head(
    is: Seq<Insn>,
    c: super::btsim::Bm,
    mem: super::btsim::BMem,
    l: BtLay,
    q: int,
    ms: int,
    next: int,
    b: int,
) -> (r: (nat, super::btsim::Bm))
    requires
        at_code(is, q, send_insns(q, l, ms, next)),
        c.m.pc == q,
        super::btrun::push_pre(c, mem, l, b),
        0 <= rsite(l) < 0x100,
        super::btrun::place(q),
        super::btrun::place(q + 2),
        super::btrun::place(q + 2 + push_len(l)),
    ensures
        r.0 >= 1,
        super::btsim::exec_b(is, c, mem, r.0) == Some(r.1),
        super::btrun::regs_ok(r.1.m),
        r.1.blk == c.blk,
        r.1.m.pc == bail_pc() || ({
            &&& r.1.m.pc == q + 2 + push_len(l)
            &&& super::check::w32(c.m.x[8]) >= 1
            &&& r.1.m.x[8] == super::check::w32(c.m.x[8]) - 1
            &&& c.m.x[6] + fsb_l(l) <= c.m.x[7]
            &&& r.1.m.x[6] == c.m.x[6] + fsb_l(l)
            &&& r.1.fr =~= super::btrun::push_fr(c.fr, b, rsite(l), c.m.x[2], c.m.x[1], c.m.x[13], c.blk, nv(l))
            &&& forall|i: int|
                0 <= i < 32 && i != 6 && i != 8 && i != 11 && i != 13 && i != 16 ==> #[trigger] r.1.m.x[i] == c.m.x[i]
        }),
        ld_free(is, c, mem, r.0),
{
    reveal(send_insns);
    let pl = push_len(l);
    let r0 = q + 2 + pl;
    let pa = chg_insns(q, 1);
    let pb = rpush_insns(q + 2, rsite(l), l);
    let rest = super::btnapl::scan_n_insns(r0, l) + send_mid(r0, l, ms) + send_back(r0 + 49) + repush_loop(
        r0 + 57,
        l,
        r0 + 67,
    ) + chg_insns(r0 + 67, 1) + push_insns(r0 + 69, super::btnapl::csite(l), l) + seq![b_to(r0 + 69 + pl, next)];
    lemma_rpush_len(q + 2, rsite(l), l);
    assert(send_insns(q, l, ms, next) =~= pa + (pb + rest));
    lemma_at_code_split(is, q, pa, pb + rest);
    lemma_at_code_split(is, q + 2, pb, rest);
    assert(super::btrun::place(bail_pc()));
    let (j1, c1) = super::btrun::lemma_charge(is, c, mem, q, 1);
    if c1.m.pc == bail_pc() {
        return (j1, c1);
    }
    assert(super::btrun::push_pre(c1, mem, l, b));
    let (j2, c2) = lemma_rpush_run(is, c1, mem, q + 2, rsite(l), l, b);
    super::btrun::lemma_then(is, c, c1, c2, mem, j1, j2);
    lemma_ld_then(is, c, c1, mem, j1, j2);
    (j1 + j2, c2)
}

/// The frames past [`lemma_send_head`]: the stack `st` the relation held,
/// with the restore marker of the scanned view (`NOTEOL` off, a scanned
/// group's) on it, as the scan (`btnapl::lemma_nscan`) reads them.
pub(crate) proof fn lemma_send_rm_stack(
    c: super::btsim::Bm,
    fr2: Seq<int>,
    mem: super::btsim::BMem,
    p: Program<u8>,
    l: BtLay,
    v: crate::vm::spec::AttemptView<u8>,
    cfg: Config,
    st: Seq<ChoiceC>,
)
    requires
        super::btnative::rel_core(c, mem, p, l, v, st),
        super::btrun::vars_enc(c.blk, l, cfg),
        c.m.x[2] == cfg.pos,
        0 <= cfg.pos <= v.s.len(),
        l.scs,
        l.napl,
        rsite_ok(p, l),
        0 <= rsite(l) < 0x100,
        c.m.x[6] + fsb_l(l) <= c.m.x[7],
        fr2 =~= super::btrun::push_fr(
            c.fr,
            st.len() * super::btnative::fw_l(l),
            rsite(l),
            c.m.x[2],
            c.m.x[1],
            c.m.x[13],
            c.blk,
            nv(l),
        ),
    ensures
        super::btnative::stack_enc(
            fr2,
            p,
            l,
            st.push(crate::vm::spec_scs::restore_mark(cfg, v.s.len() as int, false, true)),
        ),
        fr2.len() == c.fr.len(),
        forall|i: int| 0 <= i < fr2.len() ==> 0 <= #[trigger] fr2[i] < super::check::m64(),
{
    let fw = super::btnative::fw_l(l);
    let n = st.len() as int;
    let b = n * fw;
    let rm = crate::vm::spec_scs::restore_mark(cfg, v.s.len() as int, false, true);
    super::btnative::lemma_fw(l, n);
    assert(fsb_l(l) == 8 * fw);
    assert(c.m.x[6] == mem.frames + 8 * b);
    assert(8 * (b + fw) <= 8 * c.fr.len());
    assert((n + 1) * fw == b + fw) by (nonlinear_arith)
        requires
            b == n * fw,
    ;
    assert(fr2.len() == c.fr.len());
    assert(forall|i: int| 0 <= i < c.fr.len() ==> 0 <= #[trigger] fr2[i] < super::check::m64());
    assert(fr2[b] == rsite(l) && fr2[b + 1] == cfg.pos && fr2[b + 2] == v.s.len());
    assert forall|j: int| 0 <= j < nv(l) implies #[trigger] fr2[n * fw + 4 + j] == c.blk[V0 + j] by {
        assert(fr2[b + 4 + j] == c.blk[V0 + j]);
    }
    lemma_restore_frame(fr2, p, c.blk, l, cfg, v.s.len() as int, false, true, n);
    let x2 = crate::vm::spec::snap(rm);
    assert(!crate::vm::spec_napl::is_closed(rm));
    assert(!super::btnapl::closed_fr(l, rm));
    super::btnative::lemma_moved_vars(c.blk, l, cfg, x2.pc, x2.pos);
    assert(super::btnative::vars_fit(l, x2));
    assert(0 <= rsite(l) < super::btsim::nsites(l));
    assert(super::btnative::frame_enc(fr2, n * fw, p, l, rm));
    assert forall|i: int| 0 <= i < n * fw implies #[trigger] fr2[i] == c.fr[i] by {}
    super::btnative::lemma_stack_push(c.fr, fr2, p, l, st, rm);
}

/// The state model's side of a scan_substring's end (BT-scs, JS3';
/// `spec_scs::scs_step`'s `LookEnd` arm), for the end's step lemma: the
/// restore frame the template pushes first, of the scanned view with
/// `NOTEOL` off as a scanned group's (`spec_scs::restore_mark(cfg,
/// v.s.len(), false, true)`), is passed over by the scan
/// (`spec_napl::top_open`), so the mark `t` the template finds is the
/// one the state model's search finds; the view the end goes on over
/// (the marker at `t + 1`'s, `NOTEOL` off) is a prefix view whose true
/// end is its subject's length ([`rs_ok`], Q4); and the stack it goes on
/// with, that marker and the closed marker pushed, is [`scs_rel`] there.
pub(crate) proof fn lemma_send_view(
    l: BtLay,
    v: crate::vm::spec::AttemptView<u8>,
    cfg: Config,
    st: Seq<ChoiceC>,
    t: int,
)
    requires
        l.scs,
        0 <= t,
        t + 1 < st.len(),
        crate::vm::spec_scs::is_restore(st[t + 1]),
        scs_rel(l, v, st),
        0 <= crate::vm::spec::snap(st[t + 1]).pos <= v.whole.len(),
    ensures
        ({
            let rm = crate::vm::spec_scs::restore_mark(cfg, v.s.len() as int, false, true);
            let y = crate::vm::spec::snap(st[t + 1]);
            let w2 = crate::vm::spec::AttemptView { noteol: false, ..crate::vm::spec_scs::back_view(v, st[t + 1]) };
            &&& crate::vm::spec_napl::top_open(st.push(rm), true) == crate::vm::spec_napl::top_open(st, true)
            &&& !crate::vm::spec_napl::is_closed(rm)
            &&& w2 == (crate::vm::spec::AttemptView {
                s: v.whole.subrange(0, y.pos),
                noteol: false,
                in_scs: y.pc < -3,
                true_end: y.pos,
                ..v
            })
            &&& w2.s.len() == y.pos
            &&& w2.true_end == w2.s.len()
            &&& super::btnative::prefix_of(w2.s, w2.whole)
            &&& scs_rel(l, w2, st.push(rm).push(crate::vm::spec_napl::closed_mark(cfg, t)))
        }),
{
    let rm = crate::vm::spec_scs::restore_mark(cfg, v.s.len() as int, false, true);
    let y = crate::vm::spec::snap(st[t + 1]);
    let s1 = st.push(rm);
    // The scan passes over the restore frame on top.
    assert(s1.last() == rm);
    assert(s1.drop_last() =~= st);
    assert(!crate::vm::spec_napl::is_closed(rm));
    assert(!crate::vm::spec_napl::closes_c(s1));
    assert(crate::vm::spec::passed(rm, true));
    // The marker's bits (Q4): no NOTEOL; outside a scanned group the whole
    // subject.
    assert(rs_ok(st, v.whole.len() as int));
    assert(st[t + 1] == st[t + 1]);
    assert(!(y.pc == -3 || y.pc == -5));
    assert(!(y.pc < -3) ==> y.pos == v.whole.len());
    reveal(crate::vm::spec_scs::back_view);
    let w2 = crate::vm::spec::AttemptView { noteol: false, ..crate::vm::spec_scs::back_view(v, st[t + 1]) };
    assert(w2.s.len() == y.pos);
    reveal(super::btnative::prefix_of);
    assert(w2.s == w2.whole.subrange(0, w2.s.len() as int));
    // The stack it goes on with.
    let cm = crate::vm::spec_napl::closed_mark(cfg, t);
    assert(!crate::vm::spec_scs::is_restore(cm));
    assert(crate::vm::spec::snap(rm).pc == -4);
    lemma_rs_ok_push(st, v.whole.len() as int, rm);
    lemma_rs_ok_push(s1, v.whole.len() as int, cm);
}

// ---- The end's run (BT-scs, JS3') ----

/// A guarded move of the frame top up a frame at `q` ([`send_mid`]'s
/// `add x16, x6, #FS; cmp x16, x7; b.hi; mov x6, x16`): on with x6 and
/// x16 a frame up, within the limit; or the bail exit.
proof fn lemma_send_up(is: Seq<Insn>, c: super::btsim::Bm, mem: super::btsim::BMem, q: int, fs: u32) -> (r: (
    nat,
    super::btsim::Bm,
))
    requires
        8 <= q && q + 4 <= is.len(),
        is[q] == (Insn::AddImm { d: 16, n: 6, imm: fs }),
        is[q + 1] == (Insn::CmpReg { n: 16, m: 7 }),
        is[q + 2] == bc(q + 2, Cond::Hi, bail_pc()),
        is[q + 3] == (Insn::Mov { d: 6, s: 16 }),
        c.m.pc == q,
        super::btrun::regs_ok(c.m),
        super::btrun::place(q + 2),
        c.m.x[6] + fs < super::check::m64(),
    ensures
        super::btsim::exec_b(is, c, mem, r.0) == Some(r.1),
        r.0 >= 1,
        r.1.blk == c.blk && r.1.fr == c.fr,
        super::btrun::regs_ok(r.1.m),
        forall|x: int| 0 <= x < 32 && x != 6 && x != 16 ==> #[trigger] r.1.m.x[x] == c.m.x[x],
        r.1.m.pc == bail_pc() || ({
            &&& r.1.m.pc == q + 4
            &&& r.1.m.x[6] == c.m.x[6] + fs
            &&& r.1.m.x[16] == c.m.x[6] + fs
            &&& c.m.x[6] + fs <= c.m.x[7]
        }),
        ld_free(is, c, mem, r.0),
{
    assert(super::btrun::place(bail_pc()));
    super::btref::lemma_s_addimm(is, c, mem, 16, 6, fs);
    let c1 = super::btsim::exec_b(is, c, mem, 1)->0;
    vstd::arithmetic::div_mod::lemma_small_mod((c.m.x[6] + fs) as nat, super::check::m64() as nat);
    super::btrun::lemma_s_cmpreg(is, c1, mem, 16, 7);
    let c2 = super::btsim::exec_b(is, c1, mem, 1)->0;
    super::btrun::lemma_s_bc(is, c2, mem, Cond::Hi, bail_pc());
    let c3 = super::btsim::exec_b(is, c2, mem, 1)->0;
    super::btrun::lemma_then(is, c, c1, c2, mem, 1, 1);
    super::btrun::lemma_then(is, c, c2, c3, mem, 2, 1);
    lemma_ld_one(is, c, mem);
    lemma_ld_more(is, c, mem, 1, c1);
    lemma_ld_more(is, c, mem, 2, c2);
    if c3.m.pc == bail_pc() {
        return (3, c3);
    }
    super::btgroup::lemma_s_mov616(is, c3, mem);
    let c4 = super::btsim::exec_b(is, c3, mem, 1)->0;
    super::btrun::lemma_then(is, c, c3, c4, mem, 3, 1);
    lemma_ld_more(is, c, mem, 3, c3);
    (4, c4)
}

/// The pop guard at `q` ([`send_mid`]'s `sub x16, x6, #FS; cmp x16, x4;
/// b.lo`): on with x16 a frame down, within the region; or the bail exit.
proof fn lemma_send_down(is: Seq<Insn>, c: super::btsim::Bm, mem: super::btsim::BMem, q: int, fs: u32) -> (r: (
    nat,
    super::btsim::Bm,
))
    requires
        8 <= q && q + 3 <= is.len(),
        is[q] == (Insn::SubImm { d: 16, n: 6, imm: fs }),
        is[q + 1] == (Insn::CmpReg { n: 16, m: 4 }),
        is[q + 2] == bc(q + 2, Cond::Lo, bail_pc()),
        c.m.pc == q,
        super::btrun::regs_ok(c.m),
        super::btrun::place(q + 2),
        fs <= c.m.x[6],
    ensures
        super::btsim::exec_b(is, c, mem, r.0) == Some(r.1),
        r.0 >= 1,
        r.1.blk == c.blk && r.1.fr == c.fr,
        super::btrun::regs_ok(r.1.m),
        forall|x: int| 0 <= x < 32 && x != 16 ==> #[trigger] r.1.m.x[x] == c.m.x[x],
        r.1.m.x[16] == c.m.x[6] - fs,
        r.1.m.pc == bail_pc() || (r.1.m.pc == q + 3 && c.m.x[6] - fs >= c.m.x[4]),
        ld_free(is, c, mem, r.0),
{
    assert(super::btrun::place(bail_pc()));
    super::btgroup::lemma_s_sub16(is, c, mem, fs);
    let c1 = super::btsim::exec_b(is, c, mem, 1)->0;
    vstd::arithmetic::div_mod::lemma_small_mod((c.m.x[6] - fs) as nat, super::check::m64() as nat);
    super::btrun::lemma_s_cmpreg(is, c1, mem, 16, 4);
    let c2 = super::btsim::exec_b(is, c1, mem, 1)->0;
    super::btrun::lemma_s_bc(is, c2, mem, Cond::Lo, bail_pc());
    let c3 = super::btsim::exec_b(is, c2, mem, 1)->0;
    super::btrun::lemma_then(is, c, c1, c2, mem, 1, 1);
    super::btrun::lemma_then(is, c, c2, c3, mem, 2, 1);
    lemma_ld_one(is, c, mem);
    lemma_ld_more(is, c, mem, 1, c1);
    lemma_ld_more(is, c, mem, 2, c2);
    (3, c3)
}

/// [`send_mid`]'s words 4 to 15 at `r + 22`: two charged calls, each with
/// a guarded move of the frame top up a frame ([`lemma_send_up`]); on at
/// `r + 34`, or the bail exit.
proof fn lemma_send_up2(
    is: Seq<Insn>,
    c: super::btsim::Bm,
    mem: super::btsim::BMem,
    l: BtLay,
    r: int,
    ms: int,
) -> (e: (nat, super::btsim::Bm))
    requires
        at_code(is, r + 18, send_mid(r, l, ms)),
        8 <= r,
        c.m.pc == r + 22,
        super::btrun::regs_ok(c.m),
        super::btrun::place(r + 49),
        0 < fsb_l(l) < 0x1000,
        c.m.x[6] + 2 * fsb_l(l) < super::check::m64(),
    ensures
        super::btsim::exec_b(is, c, mem, e.0) == Some(e.1),
        e.0 >= 1,
        e.1.blk == c.blk && e.1.fr == c.fr,
        super::btrun::regs_ok(e.1.m),
        forall|x: int| 0 <= x < 32 && x != 6 && x != 8 && x != 16 ==> #[trigger] e.1.m.x[x] == c.m.x[x],
        e.1.m.pc == bail_pc() || ({
            &&& e.1.m.pc == r + 34
            &&& super::check::w32(c.m.x[8]) >= 2
            &&& e.1.m.x[8] == super::check::w32(c.m.x[8]) - 2
            &&& e.1.m.x[6] == c.m.x[6] + 2 * fsb_l(l)
            &&& e.1.m.x[16] == e.1.m.x[6]
            &&& e.1.m.x[6] <= c.m.x[7]
        }),
        ld_free(is, c, mem, e.0),
{
    let md = send_mid(r, l, ms);
    let fs = fsb_l(l) as u32;
    assert(fs as int == fsb_l(l));
    assert forall|j: int| 4 <= j < 16 implies is[r + 18 + j] == #[trigger] md[j] by {
        super::btrun::lemma_at(is, r + 18, md, j);
    }
    assert(at_code(is, r + 22, chg_insns(r + 22, 1))) by {
        assert(is[r + 18 + 4] == md[4] && is[r + 18 + 5] == md[5]);
    }
    assert(at_code(is, r + 28, chg_insns(r + 28, 1))) by {
        assert(is[r + 18 + 10] == md[10] && is[r + 18 + 11] == md[11]);
    }
    let (j1, c1) = super::btrun::lemma_charge(is, c, mem, r + 22, 1);
    if c1.m.pc == bail_pc() {
        return (j1, c1);
    }
    assert(is[r + 18 + 6] == md[6] && is[r + 18 + 7] == md[7] && is[r + 18 + 8] == md[8] && is[r + 18 + 9] == md[9]);
    let (j2, c2) = lemma_send_up(is, c1, mem, r + 24, fs);
    super::btrun::lemma_then(is, c, c1, c2, mem, j1, j2);
    lemma_ld_then(is, c, c1, mem, j1, j2);
    if c2.m.pc == bail_pc() {
        return (j1 + j2, c2);
    }
    let (j3, c3) = super::btrun::lemma_charge(is, c2, mem, r + 28, 1);
    super::btrun::lemma_then(is, c, c2, c3, mem, j1 + j2, j3);
    lemma_ld_then(is, c, c2, mem, j1 + j2, j3);
    if c3.m.pc == bail_pc() {
        return (j1 + j2 + j3, c3);
    }
    vstd::arithmetic::div_mod::lemma_small_mod(c2.m.x[8] as nat, 0x1_0000_0000nat);
    assert(is[r + 18 + 12] == md[12] && is[r + 18 + 13] == md[13] && is[r + 18 + 14] == md[14] && is[r + 18 + 15]
        == md[15]);
    let (j4, c4) = lemma_send_up(is, c3, mem, r + 30, fs);
    super::btrun::lemma_then(is, c, c3, c4, mem, j1 + j2 + j3, j4);
    lemma_ld_then(is, c, c3, mem, j1 + j2 + j3, j4);
    (j1 + j2 + j3 + j4, c4)
}

/// [`send_mid`]'s words 16 to 30 at `r + 34`, the frame top two frames
/// above the mark at frame `t`: the pop guard down to the frame above it,
/// its site against the restore site, its third word into `B_END`; two
/// pops back to the mark; the mark's position word into x2, x15 the zero
/// word. On at `r + 49`, or the bail exit.
proof fn lemma_send_rd(
    is: Seq<Insn>,
    c: super::btsim::Bm,
    mem: super::btsim::BMem,
    l: BtLay,
    r: int,
    ms: int,
    t: int,
) -> (e: (nat, super::btsim::Bm))
    requires
        at_code(is, r + 18, send_mid(r, l, ms)),
        8 <= r,
        c.m.pc == r + 34,
        super::btrun::regs_ok(c.m),
        super::btrun::place(r + 49),
        1 <= nv(l),
        0 < fsb_l(l) < 0x1000,
        0 <= rsite(l) < 0x100,
        0 <= t,
        c.m.x[4] == mem.frames,
        c.m.x[6] == mem.frames + 8 * ((t + 2) * super::btnative::fw_l(l)),
        c.m.x[6] <= c.m.x[7],
        8 * c.fr.len() >= c.m.x[7] - mem.frames,
        forall|i: int| 0 <= i < c.fr.len() ==> 0 <= #[trigger] c.fr[i] < super::check::m64(),
        // The frame above the mark holds a site.
        (t + 2) * super::btnative::fw_l(l) <= c.fr.len() ==> c.fr[(t + 1) * super::btnative::fw_l(l)] < 0x400,
        B_END < c.blk.len(),
        c.blk[B_ZERO as int] == 0,
    ensures
        super::btsim::exec_b(is, c, mem, e.0) == Some(e.1),
        e.0 >= 1,
        e.1.fr == c.fr,
        super::btrun::regs_ok(e.1.m),
        forall|x: int|
            0 <= x < 32 && x != 2 && x != 6 && x != 9 && x != 11 && x != 15 && x != 16 ==> #[trigger] e.1.m.x[x]
                == c.m.x[x],
        e.1.m.pc == bail_pc() || ({
            let fw = super::btnative::fw_l(l);
            &&& e.1.m.pc == r + 49
            &&& (t + 2) * fw <= c.fr.len()
            &&& c.fr[(t + 1) * fw] == rsite(l)
            &&& e.1.m.x[6] == mem.frames + 8 * (t * fw)
            &&& e.1.m.x[2] == c.fr[t * fw + 1]
            &&& e.1.m.x[15] == 0
            &&& e.1.blk == c.blk.update(B_END as int, c.fr[(t + 1) * fw + 2])
        }),
        ld_free(is, c, mem, e.0),
{
    let md = send_mid(r, l, ms);
    let fw = super::btnative::fw_l(l);
    let fs = fsb_l(l) as u32;
    assert(fs as int == fsb_l(l) && fsb_l(l) == 8 * fw);
    super::btnative::lemma_fw(l, t + 1);
    super::btnative::lemma_fw(l, t);
    let b1 = (t + 1) * fw;
    let b0 = t * fw;
    assert(b1 == b0 + fw && (t + 2) * fw == b1 + fw);
    assert((t + 2) * fw <= c.fr.len());
    assert forall|j: int| 16 <= j < 31 implies is[r + 18 + j] == #[trigger] md[j] by {
        super::btrun::lemma_at(is, r + 18, md, j);
    }
    // Down to the frame above the mark.
    assert(is[r + 18 + 16] == md[16] && is[r + 18 + 17] == md[17] && is[r + 18 + 18] == md[18]);
    let (j1, c1) = lemma_send_down(is, c, mem, r + 34, fs);
    if c1.m.pc == bail_pc() {
        return (j1, c1);
    }
    assert(c1.m.x[16] == mem.frames + 8 * b1);
    // Its site.
    assert(is[r + 18 + 19] == md[19]);
    super::btrun::lemma_s_frldr(is, c1, mem, 9, 0, b1);
    let c2 = super::btsim::exec_b(is, c1, mem, 1)->0;
    super::btrun::lemma_then(is, c, c1, c2, mem, j1, 1);
    assert(is[r + 18 + 20] == md[20] && is[r + 18 + 21] == md[21]);
    let s = c.fr[b1];
    super::btrun::lemma_s_cmp9(is, c2, mem, rsite(l) as u32);
    let c3 = super::btsim::exec_b(is, c2, mem, 1)->0;
    super::btrun::lemma_s_bc(is, c3, mem, Cond::Ne, bail_pc());
    let c4 = super::btsim::exec_b(is, c3, mem, 1)->0;
    super::btrun::lemma_then(is, c, c2, c3, mem, j1 + 1, 1);
    super::btrun::lemma_then(is, c, c3, c4, mem, j1 + 2, 1);
    let j4 = j1 + 3;
    lemma_ld_more(is, c, mem, j1, c1);
    lemma_ld_more(is, c, mem, j1 + 1, c2);
    lemma_ld_more(is, c, mem, j1 + 2, c3);
    if c4.m.pc == bail_pc() {
        return (j4, c4);
    }
    assert(s == rsite(l));
    // Its third word, the outer end, into `B_END`.
    assert(is[r + 18 + 22] == md[22] && is[r + 18 + 23] == md[23]);
    super::btrun::lemma_s_frldr(is, c4, mem, 11, 2, b1);
    let c5 = super::btsim::exec_b(is, c4, mem, 1)->0;
    super::btrun::lemma_s_str(is, c5, mem, 11, B_END);
    let c6 = super::btsim::exec_b(is, c5, mem, 1)->0;
    super::btrun::lemma_then(is, c, c4, c5, mem, j4, 1);
    super::btrun::lemma_then(is, c, c5, c6, mem, j4 + 1, 1);
    assert(c6.blk == c.blk.update(B_END as int, c.fr[b1 + 2]));
    // Two pops back to the mark.
    assert(is[r + 18 + 24] == md[24]);
    super::btgroup::lemma_s_mov616(is, c6, mem);
    let c7 = super::btsim::exec_b(is, c6, mem, 1)->0;
    super::btrun::lemma_then(is, c, c6, c7, mem, j4 + 2, 1);
    assert(c7.m.x[6] == mem.frames + 8 * b1);
    assert(is[r + 18 + 25] == md[25] && is[r + 18 + 26] == md[26] && is[r + 18 + 27] == md[27]);
    let (j8, c8) = lemma_send_down(is, c7, mem, r + 43, fs);
    super::btrun::lemma_then(is, c, c7, c8, mem, j4 + 3, j8);
    let j8t = j4 + 3 + j8;
    lemma_ld_more(is, c, mem, j4, c4);
    lemma_ld_more(is, c, mem, j4 + 1, c5);
    lemma_ld_more(is, c, mem, j4 + 2, c6);
    lemma_ld_then(is, c, c7, mem, j4 + 3, j8);
    if c8.m.pc == bail_pc() {
        return (j8t, c8);
    }
    assert(c8.m.x[16] == mem.frames + 8 * b0);
    assert(is[r + 18 + 28] == md[28] && is[r + 18 + 29] == md[29] && is[r + 18 + 30] == md[30]);
    super::btgroup::lemma_s_mov616(is, c8, mem);
    let c9 = super::btsim::exec_b(is, c8, mem, 1)->0;
    // The mark's position, and x15 the zero word.
    super::btrun::lemma_s_frldr(is, c9, mem, 2, 1, b0);
    let c10 = super::btsim::exec_b(is, c9, mem, 1)->0;
    assert(c10.blk[B_ZERO as int] == 0);
    super::btrun::lemma_s_ldr(is, c10, mem, 15, B_ZERO);
    let c11 = super::btsim::exec_b(is, c10, mem, 1)->0;
    super::btrun::lemma_then(is, c, c8, c9, mem, j8t, 1);
    super::btrun::lemma_then(is, c, c9, c10, mem, j8t + 1, 1);
    super::btrun::lemma_then(is, c, c10, c11, mem, j8t + 2, 1);
    lemma_ld_more(is, c, mem, j8t, c8);
    lemma_ld_more(is, c, mem, j8t + 1, c9);
    lemma_ld_more(is, c, mem, j8t + 2, c10);
    (j8t + 3, c11)
}

/// [`send_back`] at `t`, x14 the frames from the top down to the mark
/// negated (`btnapl::negw(rd)`): the bail exit when the mark is the top
/// frame of the stack the end found (`rd == 2`); else the outer end from
/// `B_END`, within the whole length (x12), into x1, the position within
/// it. On at `t + 8`, or the bail exit.
proof fn lemma_send_back_run(is: Seq<Insn>, c: super::btsim::Bm, mem: super::btsim::BMem, t: int, rd: int) -> (e: (
    nat,
    super::btsim::Bm,
))
    requires
        at_code(is, t, send_back(t)),
        8 <= t,
        c.m.pc == t,
        super::btrun::regs_ok(c.m),
        super::btrun::place(t + 8),
        1 <= rd < 0x1000_0000_0000_0000,
        c.m.x[14] == super::btnapl::negw(rd),
        B_END < c.blk.len(),
        0 <= c.blk[B_END as int] < super::check::m64(),
    ensures
        super::btsim::exec_b(is, c, mem, e.0) == Some(e.1),
        e.0 >= 1,
        e.1.blk == c.blk && e.1.fr == c.fr,
        super::btrun::regs_ok(e.1.m),
        forall|x: int| 0 <= x < 32 && x != 1 && x != 11 ==> #[trigger] e.1.m.x[x] == c.m.x[x],
        e.1.m.pc == bail_pc() || ({
            &&& e.1.m.pc == t + 8
            &&& rd != 2
            &&& e.1.m.x[1] == c.blk[B_END as int]
            &&& c.blk[B_END as int] <= c.m.x[12]
            &&& c.m.x[2] <= c.blk[B_END as int]
        }),
        // Nothing loaded from the subject (x1 put back past the view).
        ld_free(is, c, mem, e.0),
{
    reveal(send_back);
    let bk = send_back(t);
    assert(super::btrun::place(bail_pc()));
    assert forall|j: int| 0 <= j < 8 implies is[t + j] == #[trigger] bk[j] by {
        super::btrun::lemma_at(is, t, bk, j);
    }
    // The top guard.
    assert(is[t + 0] == bk[0] && is[t + 1] == bk[1]);
    super::btref::lemma_s_addimm(is, c, mem, 11, 14, 2);
    let c1 = super::btsim::exec_b(is, c, mem, 1)->0;
    super::btrep::lemma_s_cbx(is, c1, mem, 11, false, bail_pc());
    let c2 = super::btsim::exec_b(is, c1, mem, 1)->0;
    super::btrun::lemma_then(is, c, c1, c2, mem, 1, 1);
    lemma_ld_one(is, c, mem);
    lemma_ld_more(is, c, mem, 1, c1);
    if rd == 2 {
        assert(c1.m.x[11] == 0) by {
            vstd::arithmetic::div_mod::lemma_mod_self_0(super::check::m64());
        }
    }
    if c2.m.pc == bail_pc() {
        return (2, c2);
    }
    // The outer end, within the whole length, into x1.
    assert(is[t + 2] == bk[2] && is[t + 3] == bk[3] && is[t + 4] == bk[4]);
    super::btrun::lemma_s_ldr(is, c2, mem, 11, B_END);
    let c3 = super::btsim::exec_b(is, c2, mem, 1)->0;
    super::btrun::lemma_s_cmpreg(is, c3, mem, 11, 12);
    let c4 = super::btsim::exec_b(is, c3, mem, 1)->0;
    super::btrun::lemma_s_bc(is, c4, mem, Cond::Hi, bail_pc());
    let c5 = super::btsim::exec_b(is, c4, mem, 1)->0;
    super::btrun::lemma_then(is, c, c2, c3, mem, 2, 1);
    super::btrun::lemma_then(is, c, c3, c4, mem, 3, 1);
    super::btrun::lemma_then(is, c, c4, c5, mem, 4, 1);
    lemma_ld_more(is, c, mem, 2, c2);
    lemma_ld_more(is, c, mem, 3, c3);
    lemma_ld_more(is, c, mem, 4, c4);
    if c5.m.pc == bail_pc() {
        return (5, c5);
    }
    assert(is[t + 5] == bk[5] && is[t + 6] == bk[6] && is[t + 7] == bk[7]);
    super::btrep::lemma_s_mov(is, c5, mem, 1, 11);
    let c6 = super::btsim::exec_b(is, c5, mem, 1)->0;
    super::btrun::lemma_s_cmp21(is, c6, mem);
    let c7 = super::btsim::exec_b(is, c6, mem, 1)->0;
    super::btrun::lemma_s_bc(is, c7, mem, Cond::Hi, bail_pc());
    let c8 = super::btsim::exec_b(is, c7, mem, 1)->0;
    super::btrun::lemma_then(is, c, c5, c6, mem, 5, 1);
    super::btrun::lemma_then(is, c, c6, c7, mem, 6, 1);
    super::btrun::lemma_then(is, c, c7, c8, mem, 7, 1);
    lemma_ld_more(is, c, mem, 5, c5);
    lemma_ld_more(is, c, mem, 6, c6);
    lemma_ld_more(is, c, mem, 7, c7);
    (8, c8)
}

/// [`send_insns`]' last words from the repush loop at `a`: the `rd`
/// frames from the mark at frame `n - rd` up pushed back (x15 zero, x14
/// `btnapl::negw(rd)`), a call charged, the closed frame pushed at frame
/// `n` (x14 its third word), on at `next`; or the bail exit.
proof fn lemma_send_fin(
    is: Seq<Insn>,
    c: super::btsim::Bm,
    mem: super::btsim::BMem,
    l: BtLay,
    a: int,
    next: int,
    n: int,
    rd: int,
) -> (e: (nat, super::btsim::Bm))
    requires
        at_code(is, a, repush_loop(a, l, a + 10)),
        at_code(is, a + 10, chg_insns(a + 10, 1)),
        at_code(is, a + 12, push_insns(a + 12, super::btnapl::csite(l), l)),
        at_code(is, a + 12 + push_len(l), seq![b_to(a + 12 + push_len(l), next)]),
        c.m.pc == a,
        8 <= a,
        super::btrun::place(a + 13 + push_len(l)),
        super::btrun::place(next),
        super::btrun::regs_ok(c.m),
        1 <= nv(l) <= super::btenc::MAX_VARS,
        0 <= l.fb < 0x1000,
        0 <= super::btnapl::csite(l) < 0x100,
        1 <= rd <= n,
        c.m.x[14] == super::btnapl::negw(rd),
        c.m.x[15] == 0,
        c.m.x[6] == mem.frames + 8 * ((n - rd) * super::btnative::fw_l(l)),
        0 <= mem.frames <= c.m.x[6],
        mem.frames + 8 * (n * super::btnative::fw_l(l)) <= c.m.x[7],
        c.m.x[7] + 0x10000 < super::check::m64(),
        8 * c.fr.len() >= c.m.x[7] - mem.frames,
        forall|i: int| 0 <= i < c.fr.len() ==> 0 <= #[trigger] c.fr[i] < super::check::m64(),
        V0 + nv(l) <= c.blk.len(),
        forall|i: int| 0 <= i < c.blk.len() ==> 0 <= #[trigger] c.blk[i] < super::check::m64(),
    ensures
        super::btsim::exec_b(is, c, mem, e.0) == Some(e.1),
        e.0 >= 1,
        e.1.blk == c.blk,
        super::btrun::regs_ok(e.1.m),
        e.1.m.pc == bail_pc() || ({
            let b = n * super::btnative::fw_l(l);
            &&& e.1.m.pc == next
            &&& super::check::w32(c.m.x[8]) >= rd + 1
            &&& e.1.m.x[8] == super::check::w32(c.m.x[8]) - rd - 1
            &&& e.1.m.x[6] == mem.frames + 8 * (b + super::btnative::fw_l(l))
            &&& e.1.m.x[6] <= c.m.x[7]
            &&& e.1.fr =~= super::btrun::push_fr(
                c.fr,
                b,
                super::btnapl::csite(l),
                c.m.x[2],
                c.m.x[14],
                c.m.x[13],
                c.blk,
                nv(l),
            )
            &&& forall|x: int|
                0 <= x < 32 && x != 6 && x != 8 && x != 11 && x != 13 && x != 15 && x != 16 ==> #[trigger] e.1.m.x[x]
                    == c.m.x[x]
        }),
        // Nothing loaded from the subject.
        ld_free(is, c, mem, e.0),
{
    let fw = super::btnative::fw_l(l);
    let fs = fsb_l(l);
    let d = a + 10;
    assert(super::btrun::place(bail_pc()));
    super::btnative::lemma_fw(l, n);
    super::btnative::lemma_fw(l, n - rd);
    assert(fs == 8 * fw && 0 < fs < 0x1000);
    assert(n <= n * fw) by (nonlinear_arith)
        requires
            fw >= 1,
            n >= 0,
    ;
    assert(8 * (n * fw) < super::check::m64());
    assert(rd < super::check::m64());
    assert(c.m.x[14] == super::check::m64() - rd);
    assert(1 <= c.m.x[14]);
    assert((c.m.x[14] + rd) % super::check::m64() == 0) by {
        vstd::arithmetic::div_mod::lemma_mod_self_0(super::check::m64());
    }
    assert(8 * ((n - rd) * fw) + rd * fs == 8 * (n * fw)) by (nonlinear_arith)
        requires
            fs == 8 * fw,
    ;
    let (j1, c1) = super::btrecrun::lemma_repush(is, c, mem, l, a, d, rd);
    if c1.m.pc == bail_pc() {
        return (j1, c1);
    }
    // A call charged.
    let (j2, c2) = super::btrun::lemma_charge(is, c1, mem, d, 1);
    super::btrun::lemma_then(is, c, c1, c2, mem, j1, j2);
    lemma_ld_then(is, c, c1, mem, j1, j2);
    if c2.m.pc == bail_pc() {
        return (j1 + j2, c2);
    }
    vstd::arithmetic::div_mod::lemma_small_mod(c1.m.x[8] as nat, 0x1_0000_0000nat);
    // The closed frame pushed.
    let b = n * fw;
    assert(c2.m.x[6] == mem.frames + 8 * b);
    let (j3, c3) = super::btrun::lemma_push(is, c2, mem, d + 2, super::btnapl::csite(l), l, b);
    super::btrun::lemma_then(is, c, c2, c3, mem, j1 + j2, j3);
    lemma_ld_then(is, c, c2, mem, j1 + j2, j3);
    if c3.m.pc == bail_pc() {
        return (j1 + j2 + j3, c3);
    }
    super::btrun::lemma_at(is, d + 2 + push_len(l), seq![b_to(d + 2 + push_len(l), next)], 0);
    super::btrun::lemma_s_b(is, c3, mem, next);
    let c4 = super::btsim::exec_b(is, c3, mem, 1)->0;
    super::btrun::lemma_then(is, c, c3, c4, mem, j1 + j2 + j3, 1);
    lemma_ld_more(is, c, mem, j1 + j2 + j3, c3);
    (j1 + j2 + j3 + 1, c4)
}

/// A frame of the restore site holds a restore marker: no other choice
/// point's site is the restore site's (`rsite_ok`: its instruction is the
/// program's `Match`, below the marks' sites, `btsim::marks_ok`).
proof fn lemma_rsite_restore(fr: Seq<int>, b: int, p: Program<u8>, l: BtLay, ch: ChoiceC)
    requires
        super::btnative::frame_enc(fr, b, p, l, ch),
        l.scs,
        l.napl,
        rsite_ok(p, l),
        super::btnapl::csite_ok(p, l),
        super::btsim::marks_ok(p, l),
        forall|s: int| 0 <= s < super::btsim::nsites(l) ==> 0 <= #[trigger] l.sitek[s] < p.insts@.len(),
        fr[b] == rsite(l),
    ensures
        rs_fr(l, ch),
        crate::vm::spec_scs::is_restore(ch),
{
    super::btnapl::lemma_site_n(fr, b, p, l, ch);
    let k = l.sitek[rsite(l)];
    assert(p.insts@[k] is Match);
    assert(rsite(l) != super::btnapl::csite(l));
    assert(!crate::vm::spec_napl::is_closed(ch));
    assert(rsite(l) < l.m0);
    if !rs_fr(l, ch) {
        assert(!(ch is Mark));
        match ch {
            ChoiceC::Rep(y, aux) => {
                if y.pc < 0 {
                    assert(super::btvlb::retry_enc(fr, b, p, l, y, aux));
                }
            },
            _ => {},
        }
    }
}

/// A scan_substring's end as a step of the relation (BT-scs, JS3'), from
/// `d` past its head's charge at `q`: the bail exit, or the next head at
/// the view the restore marker above the lookaround's mark puts back,
/// `NOTEOL` off (`btnative::Nx::HeadV`), with the restore frame of the
/// view in force and the closed frame over the mark pushed, as
/// `spec_scs::scs_step`'s `LookEnd` arm says (`spec_scs::lemma_scs_look_end`).
///
/// Premises for the run invariant and the layout still to come
/// (bt-scs-view-plan): no `NOTEOL` in the block (Q2 (a)), x12 the whole
/// length (the entry stub's), the next head charging, the layout's sites
/// ([`send_ok`]) and the scans' facts (`btnapl::sframes`).
#[verifier::spinoff_prover]
pub(crate) proof fn lemma_send_step(
    is: Seq<Insn>,
    mem: super::btsim::BMem,
    p: Program<u8>,
    l: BtLay,
    v: crate::vm::spec::AttemptView<u8>,
    d: super::btsim::Bm,
    cfg: Config,
    st: Seq<ChoiceC>,
    f: nat,
    q: int,
) -> (w: super::btnative::Way)
    requires
        at_code(is, q, send_insns(q, l, l.site[l.dw[cfg.pc]], l.heads[cfg.pc + 1])),
        d.m.pc == q,
        8 <= q,
        super::btnative::rel_core(d, mem, p, l, v, st),
        d.m.x[2] == cfg.pos,
        0 <= cfg.pos <= v.s.len(),
        super::btrun::vars_enc(d.blk, l, cfg),
        super::check::w32(d.m.x[8]) <= f,
        crate::vm::spec_scs::scs_prog(p),
        crate::vm::spec::no_mark(p),
        0 <= cfg.pc < p.insts@.len(),
        p.insts@[cfg.pc] is LookEnd,
        // The layout (no mark's words, `btsim::bt_code_u`'s).
        l.scs,
        !l.mark,
        send_ok(p, l, cfg.pc),
        l.sitek[l.site[l.dw[cfg.pc]]] == l.dw[cfg.pc],
        0 <= l.fb < 0x1000,
        super::btnapl::sframes(d.fr, p, l, st),
        cfg.pc + 1 < l.heads.len(),
        super::btnative::pend(l, cfg.pc + 1) == 0,
        super::btrun::place(q + send_len(l)),
        super::btrun::place(l.heads[cfg.pc + 1]),
        // The view (the run invariant's).
        d.blk[super::btenc::B_NOTEOL as int] == 0,
        d.m.x[12] == v.whole.len(),
        v.whole.len() < 0x8000_0000_0000_0000,
        v.whole.len() < usize::MAX,
    ensures
        super::btnative::way_ok(is, mem, p, l, v, d, w, super::btnative::run_t(p, l, v, mem, cfg, st, f)),
        // Nothing loaded from the subject up to the landing, so the way
        // is the run over the window too (`btrun::lemma_way_loads`),
        // though x1 is put back past the view.
        ld_free(is, d, mem, w.j),
        // BT-scs-u part b: where it lands ([`scs_nx`], [`lemma_send_nx`]).
        !(w.nx is Bail) ==> w.nx == scs_nx(p, v, cfg, st, f),
{
    use super::btnative::{Nx, Way};
    let k = cfg.pc;
    let ms = l.site[l.dw[k]];
    let next = l.heads[k + 1];
    let fw = super::btnative::fw_l(l);
    let fs = fsb_l(l);
    let ns = st.len() as int;
    let pl = push_len(l);
    let r = q + 2 + pl;
    let a = r + 57;
    super::btnative::lemma_fw(l, ns);
    super::btnative::lemma_fw(l, ns + 1);
    super::btrun::lemma_snap_len(0, nv(l));
    assert(fs == 8 * fw && 0 < fs < 0x1000);
    // The parts of the template.
    lemma_send_code(is, q, l, ms, next);
    assert(0 <= rsite(l) < 0x100 && 0 <= super::btnapl::csite(l) < 0x100);
    // The charge and the restore frame of the view in force.
    let b = ns * fw;
    assert(super::btrun::push_pre(d, mem, l, b));
    let (j1, c1) = lemma_send_head(is, d, mem, l, q, ms, next, b);
    if c1.m.pc == bail_pc() {
        return Way { j: j1, e: c1, nx: Nx::Bail };
    }
    lemma_send_rm_stack(d, c1.fr, mem, p, l, v, cfg, st);
    let rm = crate::vm::spec_scs::restore_mark(cfg, v.s.len() as int, false, true);
    let s1 = st.push(rm);
    assert(c1.m.x[6] == mem.frames + 8 * ((ns + 1) * fw));
    assert(s1[ns] == rm);
    assert(super::btnative::frame_enc(c1.fr, ns * fw, p, l, rm));
    assert(rs_fr(l, rm));
    // x14 from the zero word, then the scan.
    super::btnapl::lemma_scan_n_len(r, l);
    super::btrun::lemma_at(is, r, super::btnapl::scan_n_insns(r, l), 0);
    assert(super::btnapl::scan_n_insns(r, l)[0] == (Insn::LdrBlk { t: 14, k: B_ZERO })) by {
        reveal(super::btnapl::scan_n_insns);
    }
    super::btrun::lemma_s_ldr(is, c1, mem, 14, B_ZERO);
    let c2 = super::btsim::exec_b(is, c1, mem, 1)->0;
    super::btrun::lemma_then(is, d, c1, c2, mem, j1, 1);
    lemma_ld_more(is, d, mem, j1, c1);
    assert(c2.m.x[14] == super::btnapl::negw(0));
    assert(8 * ((ns + 1) * fw) < super::check::m64());
    assert(fw >= 4);
    assert(s1.len() < 0x1000_0000_0000_0000) by (nonlinear_arith)
        requires
            8 * ((ns + 1) * fw) < super::check::m64(),
            fw >= 4,
            ns >= 0,
            s1.len() == ns + 1,
    ;
    assert(super::btnapl::sframes(c2.fr, p, l, s1));
    let (j3, c3, tt) = super::btnapl::lemma_nscan(is, c2, mem, p, l, s1, r, ns + 1, ms);
    super::btrun::lemma_then(is, d, c2, c3, mem, j1 + 1, j3);
    lemma_ld_then(is, d, c2, mem, j1 + 1, j3);
    let j3t = (j1 + 1 + j3) as nat;
    if c3.m.pc == bail_pc() {
        return Way { j: j3t, e: c3, nx: Nx::Bail };
    }
    assert(s1.subrange(0, ns + 1) =~= s1);
    lemma_send_mark(c2.fr, p, l, st, rm, k, tt);
    // The frame above the mark read, the mark's position, the outer end.
    assert((tt + 2) * fw <= (ns + 1) * fw && (tt + 2) * fw == tt * fw + 2 * fw) by (nonlinear_arith)
        requires
            0 <= tt < ns,
            fw >= 1,
    ;
    let (j4, c4) = lemma_send_up2(is, c3, mem, l, r, ms);
    super::btrun::lemma_then(is, d, c3, c4, mem, j3t, j4);
    lemma_ld_then(is, d, c3, mem, j3t, j4);
    let j4t = (j3t + j4) as nat;
    if c4.m.pc == bail_pc() {
        return Way { j: j4t, e: c4, nx: Nx::Bail };
    }
    let (j5, c5) = lemma_send_rd(is, c4, mem, l, r, ms, tt);
    super::btrun::lemma_then(is, d, c4, c5, mem, j4t, j5);
    lemma_ld_then(is, d, c4, mem, j4t, j5);
    let j5t = (j4t + j5) as nat;
    if c5.m.pc == bail_pc() {
        return Way { j: j5t, e: c5, nx: Nx::Bail };
    }
    let rd = ns + 1 - tt;
    let (j6, c6) = lemma_send_back_run(is, c5, mem, r + 49, rd);
    super::btrun::lemma_then(is, d, c5, c6, mem, j5t, j6);
    lemma_ld_then(is, d, c5, mem, j5t, j6);
    let j6t = (j5t + j6) as nat;
    if c6.m.pc == bail_pc() {
        return Way { j: j6t, e: c6, nx: Nx::Bail };
    }
    let (j7, e) = lemma_send_fin(is, c6, mem, l, a, next, ns + 1, rd);
    super::btrun::lemma_then(is, d, c6, e, mem, j6t, j7);
    lemma_ld_then(is, d, c6, mem, j6t, j7);
    let j7t = (j6t + j7) as nat;
    if e.m.pc == bail_pc() {
        return Way { j: j7t, e, nx: Nx::Bail };
    }
    // The mark at `tt` below the top: the frame above it is a restore
    // marker of the stack the relation held.
    assert(rd >= 3);
    let fr2 = c2.fr;
    let y = crate::vm::spec::snap(st[tt + 1]);
    let m = crate::vm::spec::snap(st[tt]);
    assert(s1[tt + 1] == st[tt + 1] && s1[tt] == st[tt]);
    assert(super::btnative::frame_enc(fr2, (tt + 1) * fw, p, l, st[tt + 1]));
    lemma_rsite_restore(fr2, (tt + 1) * fw, p, l, st[tt + 1]);
    assert(rs_enc(fr2, (tt + 1) * fw, p, l, y));
    assert(c6.m.x[1] == y.pos);
    assert(0 <= y.pos <= v.whole.len());
    assert(e.m.x[2] == m.pos && m.pos <= y.pos);
    vstd::arithmetic::div_mod::lemma_small_mod(c1.m.x[8] as nat, 0x1_0000_0000nat);
    vstd::arithmetic::div_mod::lemma_small_mod(c6.m.x[8] as nat, 0x1_0000_0000nat);
    assert(e.m.x[8] + 4 + rd == super::check::w32(d.m.x[8]));
    // The closed frame over the stack with the restore marker.
    let bb = (ns + 1) * fw;
    assert(c6.blk == d.blk.update(B_END as int, y.pos));
    assert(super::btrun::vars_enc(c6.blk, l, cfg));
    assert(8 * e.fr.len() >= 8 * (bb + fw));
    lemma_send_closed(c6, e.fr, p, l, cfg, s1, tt);
    assert(e.m.x[6] == mem.frames + 8 * (bb + fw));
    let nx = lemma_send_land(is, mem, p, l, v, d, e, cfg, st, f, tt);
    Way { j: j7t, e, nx }
}

/// [`lemma_send_step`]'s landing: `e` at the next head, the restore frame
/// and the closed frame pushed, x1 the end the restore marker above the
/// mark at `t` puts back, x2 the mark's position, `B_END` that end.
#[verifier::spinoff_prover]
proof fn lemma_send_land(
    is: Seq<Insn>,
    mem: super::btsim::BMem,
    p: Program<u8>,
    l: BtLay,
    v: crate::vm::spec::AttemptView<u8>,
    d: super::btsim::Bm,
    e: super::btsim::Bm,
    cfg: Config,
    st: Seq<ChoiceC>,
    f: nat,
    t: int,
) -> (nx: super::btnative::Nx)
    requires
        super::btnative::rel_core(d, mem, p, l, v, st),
        super::btrun::vars_enc(d.blk, l, cfg),
        super::check::w32(d.m.x[8]) <= f,
        crate::vm::spec_scs::scs_prog(p),
        crate::vm::spec::no_mark(p),
        0 <= cfg.pc < p.insts@.len(),
        p.insts@[cfg.pc] is LookEnd,
        l.scs,
        !l.mark,
        send_ok(p, l, cfg.pc),
        cfg.pc + 1 < l.heads.len(),
        super::btnative::pend(l, cfg.pc + 1) == 0,
        d.blk[super::btenc::B_NOTEOL as int] == 0,
        v.whole.len() < 0x8000_0000_0000_0000,
        v.whole.len() < usize::MAX,
        // The mark found and the restore marker above it.
        0 <= t && t + 1 < st.len(),
        t == crate::vm::spec_napl::top_open(
            st.push(crate::vm::spec_scs::restore_mark(cfg, v.s.len() as int, false, true)),
            true,
        ),
        crate::vm::spec_scs::is_restore(st[t + 1]),
        st[t] is Mark,
        crate::vm::spec_scs::scs_at(p, crate::vm::spec::snap(st[t]).pc),
        p.insts@[crate::vm::spec::snap(st[t]).pc]->end as int == cfg.pc,
        0 <= crate::vm::spec::snap(st[t]).pos <= crate::vm::spec::snap(st[t + 1]).pos <= v.whole.len(),
        // The machine.
        super::btrun::regs_ok(e.m),
        e.m.pc == l.heads[cfg.pc + 1],
        e.m.x[1] == crate::vm::spec::snap(st[t + 1]).pos,
        e.m.x[2] == crate::vm::spec::snap(st[t]).pos,
        e.m.x[4] == d.m.x[4],
        e.m.x[7] == d.m.x[7],
        e.m.x[6] == mem.frames + 8 * ((st.len() + 2) * super::btnative::fw_l(l)),
        e.m.x[6] <= e.m.x[7],
        e.m.x[8] + 2 <= super::check::w32(d.m.x[8]),
        e.fr.len() == d.fr.len(),
        forall|i: int| 0 <= i < e.fr.len() ==> 0 <= #[trigger] e.fr[i] < super::check::m64(),
        super::btnative::stack_enc(
            e.fr,
            p,
            l,
            st.push(crate::vm::spec_scs::restore_mark(cfg, v.s.len() as int, false, true)).push(
                crate::vm::spec_napl::closed_mark(cfg, t),
            ),
        ),
        e.blk == d.blk.update(B_END as int, crate::vm::spec::snap(st[t + 1]).pos),
    ensures
        super::btnative::lands(is, mem, p, l, v, e, nx, super::btnative::run_t(p, l, v, mem, cfg, st, f)),
        // BT-scs-u part b: where it lands ([`lemma_send_nx`]).
        nx == scs_nx(p, v, cfg, st, f),
{
    // Q4: the stack's restore markers, `rel_core`'s.
    lemma_rs_inv_rel(l, v, st);
    let fw = super::btnative::fw_l(l);
    let k = cfg.pc;
    let y = crate::vm::spec::snap(st[t + 1]);
    let m = crate::vm::spec::snap(st[t]);
    let rm = crate::vm::spec_scs::restore_mark(cfg, v.s.len() as int, false, true);
    let s1 = st.push(rm);
    super::btnative::lemma_fw(l, st.len() as int + 1);
    // The state model's side.
    lemma_send_view(l, v, cfg, st, t);
    let w2 = crate::vm::spec::AttemptView { noteol: false, ..crate::vm::spec_scs::back_view(v, st[t + 1]) };
    let cm = crate::vm::spec_napl::closed_mark(cfg, t);
    let st2 = s1.push(cm);
    let n2 = crate::vm::spec::moved(cfg, k + 1, m.pos);
    let f2 = (f - 2) as nat;
    vstd::arithmetic::div_mod::lemma_small_mod(e.m.x[8] as nat, 0x1_0000_0000nat);
    lemma_send_vm(p, l.ctx, v, mem.last, cfg, st, f, t);
    lemma_send_nx(p, v, cfg, st, f, t);
    // The relation at the view put back.
    let m2 = super::btnative::vmem(mem, w2);
    assert(super::btrun::call_words(e.blk, w2));
    assert(super::btrun::data_in(e.blk, l));
    assert(st2.len() == st.len() + 2);
    assert(e.m.x[6] == m2.frames + 8 * (st2.len() * fw));
    assert(forall|i: int| 0 <= i < e.blk.len() ==> 0 <= #[trigger] e.blk[i] < super::check::m64());
    lemma_rs_inv_rel(l, w2, st2);
    // The view's bits there: outside a scanned group the marker puts back
    // the whole subject (Q4).
    assert(!w2.in_scs ==> w2.whole == w2.s) by {
        if !w2.in_scs {
            assert(crate::vm::spec_scs::is_restore(st[t + 1]));
            assert(y.pos == v.whole.len());
            assert(w2.s =~= v.whole);
        }
    }
    lemma_vs_inv_back(l, v, w2);
    // BT-link S2: no recursion beside a scan_substring.
    assert(!l.rec) by {
        reveal(crate::vm::spec_scs::scs_prog);
    }
    assert(super::btnative::rel_core(e, m2, p, l, w2, st2));
    assert(super::btrun::vars_enc(e.blk, l, cfg));
    super::btnative::lemma_moved_vars(e.blk, l, cfg, k + 1, m.pos);
    assert(super::btnative::at_head(e, m2, p, l, w2, n2, st2, f2));
    reveal(super::btnative::lands_view);
    super::btnative::Nx::HeadV(w2, n2, st2, f2)
}

/// The closed frame [`lemma_send_fin`] pushes at frame `s1.len()` over
/// the mark at `t` (x14 `btnapl::negw(s1.len() - t)`): the stack `s1`
/// with `spec_napl::closed_mark(cfg, t)` on it.
proof fn lemma_send_closed(
    c: super::btsim::Bm,
    fr3: Seq<int>,
    p: Program<u8>,
    l: BtLay,
    cfg: Config,
    s1: Seq<ChoiceC>,
    t: int,
)
    requires
        fr3 =~= super::btrun::push_fr(
            c.fr,
            s1.len() * super::btnative::fw_l(l),
            super::btnapl::csite(l),
            c.m.x[2],
            c.m.x[14],
            c.m.x[13],
            c.blk,
            nv(l),
        ),
        super::btnapl::sframes(c.fr, p, l, s1),
        super::btrun::regs_ok(c.m),
        V0 + nv(l) <= c.blk.len(),
        forall|j: int| 0 <= j < c.blk.len() ==> 0 <= #[trigger] c.blk[j] < super::check::m64(),
        8 * fr3.len() >= 8 * (s1.len() * super::btnative::fw_l(l) + super::btnative::fw_l(l)),
        0 <= t < s1.len(),
        c.m.x[14] == super::btnapl::negw(s1.len() - t),
        super::btrun::vars_enc(c.blk, l, cfg),
        0 <= super::btnapl::csite(l) < 0x100,
    ensures
        super::btnative::stack_enc(fr3, p, l, s1.push(crate::vm::spec_napl::closed_mark(cfg, t))),
        fr3.len() == c.fr.len(),
        forall|i: int| 0 <= i < fr3.len() ==> 0 <= #[trigger] fr3[i] < super::check::m64(),
{
    let fw = super::btnative::fw_l(l);
    let n = s1.len() as int;
    super::btnative::lemma_fw(l, n);
    super::btnative::lemma_push_fr(c, fr3, n * fw, super::btnapl::csite(l), l);
    assert((n + 1) * fw <= fr3.len());
    super::btnapl::lemma_closed_frame(fr3, c.blk, p, l, cfg, n, t);
    super::btnative::lemma_stack_push(c.fr, fr3, p, l, s1, crate::vm::spec_napl::closed_mark(cfg, t));
}

/// [`lemma_send_step`]'s state model: `spec_csm::vm_run_csm` at the end
/// takes `spec_scs::scs_step`'s `LookEnd` arm ([`lemma_send_view`]'s view
/// and stack), two steps' fuel, the last mark kept.
proof fn lemma_send_vm(
    p: Program<u8>,
    ctx: Seq<int>,
    v: crate::vm::spec::AttemptView<u8>,
    last: int,
    cfg: Config,
    st: Seq<ChoiceC>,
    f: nat,
    t: int,
)
    requires
        crate::vm::spec_scs::scs_prog(p),
        crate::vm::spec::no_mark(p),
        0 <= cfg.pc < p.insts@.len(),
        p.insts@[cfg.pc] is LookEnd,
        f >= 2,
        t == crate::vm::spec_napl::top_open(st, true),
        0 <= t && t + 1 < st.len(),
        crate::vm::spec_scs::is_restore(st[t + 1]),
        st[t] is Mark,
        crate::vm::spec_scs::scs_at(p, crate::vm::spec::snap(st[t]).pc),
        p.insts@[crate::vm::spec::snap(st[t]).pc]->end as int == cfg.pc,
    ensures
        crate::vm::spec_csm::vm_run_csm(p, ctx, v, last, cfg, st, f) == crate::vm::spec_csm::vm_run_csm(
            p,
            ctx,
            crate::vm::spec::AttemptView { noteol: false, ..crate::vm::spec_scs::back_view(v, st[t + 1]) },
            last,
            crate::vm::spec::moved(cfg, cfg.pc + 1, crate::vm::spec::snap(st[t]).pos),
            st.push(crate::vm::spec_scs::restore_mark(cfg, v.s.len() as int, false, true)).push(
                crate::vm::spec_napl::closed_mark(cfg, t),
            ),
            (f - 2) as nat,
        ),
{
    // #2108: a scan_substring's `LookEnd` is no group lookaround's.
    if crate::vm::spec_scs::g_end(p, cfg.pc) {
        crate::vm::spec_scs::lemma_g_end_not_scs(p, crate::vm::spec::snap(st[t]).pc, cfg.pc);
    }
    crate::vm::spec_scs::lemma_run_csm_scs(p, ctx, v, last, cfg, st, f);
    crate::vm::spec_scs::lemma_scs_look_end(p, v, cfg, st, t);
    assert(crate::vm::spec_scs::scs_cost(p, cfg) == 2);
}

/// [`lemma_send_step`]'s landing as [`scs_nx`] says it (BT-scs-u part b):
/// the head past the `LookEnd` at the mark's position, over the view the
/// restore marker above the mark puts back with `NOTEOL` off, the restore
/// marker of the view in force and the closed marker pushed, two steps'
/// fuel spent. A lemma of its own, for [`lemma_send_land`]'s headroom.
#[verifier::spinoff_prover]
proof fn lemma_send_nx(p: Program<u8>, v: crate::vm::spec::AttemptView<u8>, cfg: Config, st: Seq<ChoiceC>, f: nat, t: int)
    requires
        0 <= cfg.pc < p.insts@.len(),
        p.insts@[cfg.pc] is LookEnd,
        f >= 2,
        t == crate::vm::spec_napl::top_open(st, true),
        0 <= t && t + 1 < st.len(),
        crate::vm::spec_scs::is_restore(st[t + 1]),
        st[t] is Mark,
        crate::vm::spec_scs::scs_at(p, crate::vm::spec::snap(st[t]).pc),
        p.insts@[crate::vm::spec::snap(st[t]).pc]->end as int == cfg.pc,
    ensures
        scs_nx(p, v, cfg, st, f) == super::btnative::Nx::HeadV(
            crate::vm::spec::AttemptView { noteol: false, ..crate::vm::spec_scs::back_view(v, st[t + 1]) },
            crate::vm::spec::moved(cfg, cfg.pc + 1, crate::vm::spec::snap(st[t]).pos),
            st.push(crate::vm::spec_scs::restore_mark(cfg, v.s.len() as int, false, true)).push(
                crate::vm::spec_napl::closed_mark(cfg, t),
            ),
            (f - 2) as nat,
        ),
{
    crate::vm::spec_scs::lemma_scs_look_end(p, v, cfg, st, t);
    assert(crate::vm::spec_scs::scs_cost(p, cfg) == 2);
}

/// What the scan of [`lemma_send_step`] found, the mark at `t` of
/// `st.push(rm)` of its own `LookStart`'s site (`ms`): a lookaround's mark
/// of `st` itself (the restore frame `rm` on top has the restore site),
/// the end's `LookStart`'s, its position in its frame's second word; the
/// frame above it holds a site.
proof fn lemma_send_mark(fr: Seq<int>, p: Program<u8>, l: BtLay, st: Seq<ChoiceC>, rm: ChoiceC, k: int, t: int)
    requires
        super::btnapl::sframes(fr, p, l, st.push(rm)),
        rs_fr(l, rm),
        super::btnative::frame_enc(fr, st.len() * super::btnative::fw_l(l), p, l, rm),
        send_ok(p, l, k),
        l.sitek[l.site[l.dw[k]]] == l.dw[k],
        0 <= t < st.len() + 1,
        fr[t * super::btnative::fw_l(l)] == l.site[l.dw[k]],
    ensures
        t < st.len(),
        st[t] matches ChoiceC::Mark(_, kk) && kk is Look,
        crate::vm::spec::snap(st[t]).pc == l.dw[k],
        crate::vm::spec_scs::scs_at(p, l.dw[k]),
        p.insts@[l.dw[k]]->end as int == k,
        fr[t * super::btnative::fw_l(l) + 1] == crate::vm::spec::snap(st[t]).pos,
        0 <= crate::vm::spec::snap(st[t]).pos,
        fr[(t + 1) * super::btnative::fw_l(l)] < 0x400,
{
    let fw = super::btnative::fw_l(l);
    let s1 = st.push(rm);
    let j = l.dw[k];
    let ms = l.site[j];
    super::btnative::lemma_fw(l, st.len() as int);
    super::btnative::lemma_fw(l, t);
    assert(p.insts@[j] is LookStart);
    assert(p.insts@[l.sitek[rsite(l)]] is Match);
    assert(ms != rsite(l));
    // Not the restore frame on top.
    super::btnapl::lemma_site_n(fr, st.len() * fw, p, l, rm);
    assert(t != st.len());
    assert(s1[t] == st[t]);
    assert(super::btnative::frame_enc(fr, t * fw, p, l, st[t]));
    super::btnapl::lemma_site_n(fr, t * fw, p, l, st[t]);
    assert(ms != super::btnapl::csite(l));
    assert(ms >= l.l0);
    assert(!rs_fr(l, st[t]));
    // The frame above it.
    assert(s1[t + 1] == s1[t + 1]);
    assert(super::btnative::frame_enc(fr, (t + 1) * fw, p, l, s1[t + 1]));
}

/// [`send_insns`] at `q`, in its parts for [`lemma_send_step`]'s run.
proof fn lemma_send_code(is: Seq<Insn>, q: int, l: BtLay, ms: int, next: int)
    requires
        at_code(is, q, send_insns(q, l, ms, next)),
        0 <= nv(l),
    ensures
        ({
            let r = q + 2 + push_len(l);
            let a = r + 57;
            &&& at_code(is, r, super::btnapl::scan_n_insns(r, l))
            &&& at_code(is, r + 18, send_mid(r, l, ms))
            &&& at_code(is, r + 18, super::btnapl::lmid_insns(r, l, ms))
            &&& at_code(is, r + 49, send_back(r + 49))
            &&& at_code(is, a, repush_loop(a, l, a + 10))
            &&& at_code(is, a + 10, chg_insns(a + 10, 1))
            &&& at_code(is, a + 12, push_insns(a + 12, super::btnapl::csite(l), l))
            &&& at_code(is, a + 12 + push_len(l), seq![b_to(a + 12 + push_len(l), next)])
            &&& a + 13 + push_len(l) == q + send_len(l)
        }),
{
    let r = q + 2 + push_len(l);
    let a = r + 57;
    let d = a + 10;
    let g = d + 2 + push_len(l);
    let c1 = chg_insns(q, 1);
    let rp = rpush_insns(q + 2, rsite(l), l);
    let sc = super::btnapl::scan_n_insns(r, l);
    let md = send_mid(r, l, ms);
    let bk = send_back(r + 49);
    let rl = repush_loop(a, l, d);
    let ch = chg_insns(d, 1);
    let ps = push_insns(d + 2, super::btnapl::csite(l), l);
    let tl = seq![b_to(g, next)];
    lemma_send_parts(q, l, ms, next);
    lemma_rpush_len(q + 2, rsite(l), l);
    lemma_send_back_len(r + 49);
    super::btnapl::lemma_scan_n_len(r, l);
    super::btrun::lemma_snap_len(0, nv(l));
    assert(ps.len() == push_len(l));
    lemma_at_code_split(is, q, c1 + rp + sc + md + bk + rl + ch + ps, tl);
    lemma_at_code_split(is, q, c1 + rp + sc + md + bk + rl + ch, ps);
    lemma_at_code_split(is, q, c1 + rp + sc + md + bk + rl, ch);
    lemma_at_code_split(is, q, c1 + rp + sc + md + bk, rl);
    lemma_at_code_split(is, q, c1 + rp + sc + md, bk);
    lemma_at_code_split(is, q, c1 + rp + sc, md);
    lemma_at_code_split(is, q, c1 + rp, sc);
    let lm = super::btnapl::lmid_insns(r, l, ms);
    super::emit::flags::lemma_at_sub(is, r + 18, md, 0, lm);
}

/// The restore site's resume as a step of the relation (BT-scs, JS3'):
/// the backtrack routine has popped a restore marker `Mark(y, Look)`
/// (its third word, the end it puts back, in x14), and the resume puts
/// the end back and backtracks on over the view the marker restores,
/// `spec_scs::rs_view(v, y)`, landing at the backtrack routine at that
/// view (`btnative::Nx::BackV`), or bails.
///
/// The premises on the marker's bits are the run invariant's
/// (bt-scs-view-plan): no `NOTEOL` in the view in force nor in the one
/// put back (Q2 (a), a call with `NOTEOL` off), and a marker that puts
/// back a view outside a scanned group puts back the whole subject (Q4).
pub(crate) proof fn lemma_rs_resume(
    is: Seq<Insn>,
    mem: super::btsim::BMem,
    p: Program<u8>,
    l: BtLay,
    v: crate::vm::spec::AttemptView<u8>,
    d: super::btsim::Bm,
    rest: Seq<ChoiceC>,
    y: Config,
    f: nat,
    q: int,
) -> (w: super::btnative::Way)
    requires
        at_code(is, q, rs_res_insns(l, q)),
        d.m.pc == q,
        super::btrun::place(q),
        super::btrun::place(q + 8),
        super::btrun::place(l.back),
        8 <= l.back,
        l.scs,
        !crate::vm::spec_scs::no_scs(p),
        super::btnative::rel_core(d, mem, p, l, v, rest),
        crate::vm::spec_scs::restore_pc(y.pc),
        d.m.x[14] == y.pos,
        d.m.x[12] == v.whole.len(),
        v.whole.len() < 0x8000_0000_0000_0000,
        v.whole.len() < usize::MAX,
        super::check::w32(d.m.x[8]) <= f,
        // Q4: the stack's restore markers' bits ([`rs_ok`]), and the call's
        // NOTEOL off (Q2 (a)).
        d.blk[super::btenc::B_NOTEOL as int] == 0,
        scs_rel(l, v, rest.push(ChoiceC::Mark(y, crate::vm::spec::MarkKind::Look))),
    ensures
        super::btnative::way_ok(
            is,
            mem,
            p,
            l,
            v,
            d,
            w,
            super::btnative::back_t(p, l, v, mem, rest.push(ChoiceC::Mark(y, crate::vm::spec::MarkKind::Look)), f),
        ),
        // Nothing loaded from the subject up to the landing (x1 put back
        // past the view), for the window (`btrun::lemma_way_loads`).
        ld_free(is, d, mem, w.j),
        // BT-scs-u part b: it lands below the marker at the view it puts
        // back, with one less.
        !(w.nx is Bail) ==> f >= 1 && w.nx == super::btnative::Nx::BackV(
            crate::vm::spec_scs::rs_view(v, y),
            rest,
            (f - 1) as nat,
        ),
{
    use super::btnative::{Nx, Way};
    let top = ChoiceC::Mark(y, crate::vm::spec::MarkKind::Look);
    let st = rest.push(top);
    // The popped marker's bits (Q4).
    assert(crate::vm::spec_scs::is_restore(top));
    lemma_rs_ok_top(st, v.whole.len() as int);
    assert(st.last() == top);
    assert(!(y.pc == -3 || y.pc == -5));
    assert(!(y.pc < -3) ==> y.pos == v.whole.len());
    let (j, e) = lemma_rs_res_run(is, mem, l, d, q);
    if e.m.pc == bail_pc() {
        return Way { j, e, nx: Nx::Bail };
    }
    // The state model: the marker popped, a step, on over its view.
    crate::vm::spec_csm::lemma_back_csm_unfold(p, l.ctx, v, mem.last, st, f);
    assert(st.drop_last() =~= rest);
    assert(st.last() == top);
    assert(!crate::vm::spec::mark_neg(p, y, crate::vm::spec::MarkKind::Look));
    assert(!crate::vm::spec::look_c_at(p, y.pc));
    assert(!crate::vm::spec::mark_cond(p, y, crate::vm::spec::MarkKind::Look));
    assert(f >= 1);
    let f1 = (f - 1) as nat;
    let w2 = crate::vm::spec_scs::rs_view(v, y);
    crate::vm::spec_scs::lemma_cs_view(p, v, top);
    reveal(crate::vm::spec_scs::back_view);
    assert(crate::vm::spec_scs::is_restore(top));
    assert(crate::vm::spec_scs::cs_view(p, v, top) == w2);
    // The machine: x1 the end put back, one call fewer, all else kept.
    let m2 = super::btnative::vmem(mem, w2);
    assert(super::btnative::back_t(p, l, v, mem, st, f) == super::btnative::back_t(p, l, w2, m2, rest, f1));
    assert(e.m.x[1] == y.pos);
    assert(y.pos <= v.whole.len());
    super::btnative::lemma_prefix_at(v.s, v.whole);
    assert(w2.s.len() == y.pos);
    reveal(super::btnative::prefix_of);
    assert(w2.s == w2.whole.subrange(0, w2.s.len() as int));
    assert(super::btnative::prefix_of(w2.s, w2.whole));
    assert(super::btrun::call_words(e.blk, w2));
    assert(m2.subj == w2.s);
    assert(w2.true_end == w2.s.len());
    assert(e.m.x[4] == d.m.x[4] && e.m.x[6] == d.m.x[6] && e.m.x[7] == d.m.x[7]);
    vstd::arithmetic::div_mod::lemma_small_mod((super::check::w32(d.m.x[8]) - 1) as nat, 0x1_0000_0000nat);
    assert(super::check::w32(e.m.x[8]) <= mem.k);
    assert(super::btrun::regs_ok(e.m));
    assert(e.m.x[1] == w2.s.len());
    assert(w2.s.len() < 0x8000_0000_0000_0000);
    assert(w2.s.len() < usize::MAX);
    assert(m2.cls == l.cls && m2.fold == l.fold);
    assert(e.m.x[4] == m2.frames);
    assert(super::btnative::stack_enc(e.fr, p, l, rest));
    assert(super::btrun::data_in(e.blk, l));
    assert(e.blk[super::btenc::B_AT as int] == m2.at);
    assert(e.blk[super::btenc::B_HI as int] == m2.hi);
    // The view's bits there (Q4): NOTEOL off, the whole subject outside a
    // scanned group.
    assert(!w2.in_scs ==> w2.whole == w2.s) by {
        if !w2.in_scs {
            assert(w2.s =~= v.whole);
        }
    }
    lemma_vs_inv_back(l, v, w2);
    assert(super::btnative::rel_core(e, m2, p, l, w2, rest));
    assert(super::btnative::at_back(e, m2, p, l, w2, rest, f1));
    reveal(super::btnative::lands_view);
    assert(super::btnative::lands_view(mem, p, l, v, e, Nx::BackV(w2, rest, f1), super::btnative::back_t(p, l, v, mem, st, f)));
    Way { j, e, nx: Nx::BackV(w2, rest, f1) }
}

/// The run of a restore frame's push for site `s` at `q`
/// ([`rpush_insns`]): `btrun::lemma_push`'s, with the current end x1 in
/// the frame's third word where a push has x14.
pub(crate) proof fn lemma_rpush_run(
    is: Seq<Insn>,
    c: super::btsim::Bm,
    mem: super::btsim::BMem,
    q: int,
    s: int,
    l: BtLay,
    b: int,
) -> (r: (nat, super::btsim::Bm))
    requires
        at_code(is, q, rpush_insns(q, s, l)),
        c.m.pc == q,
        super::btrun::push_pre(c, mem, l, b),
        0 <= s < 0x100,
        super::btrun::place(q),
        super::btrun::place(q + push_len(l)),
    ensures
        super::btrun::regs_ok(r.1.m),
        r.0 >= 1,
        super::btsim::exec_b(is, c, mem, r.0) == Some(r.1),
        r.1.blk == c.blk,
        r.1.m.pc == bail_pc() || ({
            &&& r.1.m.pc == q + push_len(l)
            &&& c.m.x[6] + fsb_l(l) <= c.m.x[7]
            &&& r.1.m.x[6] == c.m.x[6] + fsb_l(l)
            &&& r.1.fr =~= super::btrun::push_fr(c.fr, b, s, c.m.x[2], c.m.x[1], c.m.x[13], c.blk, nv(l))
            &&& forall|i: int| 0 <= i < 32 && i != 6 && i != 11 && i != 13 && i != 16 ==> #[trigger] r.1.m.x[i] == c.m.x[i]
        }),
        // x1 is kept up to the landing (main's (A)); nothing loaded from
        // the subject.
        x1_kept(is, c, mem, r.0),
        r.1.m.x[1] == c.m.x[1],
        ld_free(is, c, mem, r.0),
{
    use super::btrun::{lemma_at, lemma_s, lemma_s_bc, lemma_s_cmpreg, lemma_s_frstr, lemma_then};
    use super::btsim::exec_b;
    use super::check::m64;
    reveal(rpush_insns);
    let t = rpush_insns(q, s, l);
    let fs = fsb_l(l);
    let nv = nv(l);
    let head = seq![
        Insn::AddImm { d: 16, n: 6, imm: fs as u32 },
        Insn::CmpReg { n: 16, m: 7 },
        bc(q + 2, Cond::Hi, bail_pc()),
        Insn::FrStr { t: 13, k: 3 },
        Insn::SubsX13 { imm: l.fb as u32 },
        bc(q + 5, Cond::Lo, bail_pc()),
        Insn::Movz { t: 11, imm: s as u32 },
        Insn::FrStr { t: 11, k: 0 },
        Insn::FrStr { t: 2, k: 1 },
        Insn::FrStr { t: 1, k: 2 },
    ];
    let sn = snap_insns(0, nv);
    let tl = seq![Insn::Mov { d: 6, s: 16 }];
    assert(t == head + sn + tl);
    lemma_at_code_split(is, q, head + sn, tl);
    lemma_at_code_split(is, q, head, sn);
    assert forall|j: int| 0 <= j < 10 implies is[q + j] == #[trigger] head[j] by {
        lemma_at(is, q, head, j);
    }
    reveal(super::check::step_bt);
    let x6 = c.m.x[6];
    // 0, 1, 2: room for the frame.
    lemma_s(is, c, mem, head[0]);
    vstd::arithmetic::div_mod::lemma_small_mod((x6 + fs) as nat, m64() as nat);
    let c1 = exec_b(is, c, mem, 1)->0;
    assert(c1.m.x == c.m.x.update(16, x6 + fs));
    lemma_s_cmpreg(is, c1, mem, 16, 7);
    let c2 = exec_b(is, c1, mem, 1)->0;
    lemma_s_bc(is, c2, mem, Cond::Hi, bail_pc());
    let c3 = exec_b(is, c2, mem, 1)->0;
    lemma_then(is, c, c1, c2, mem, 1, 1);
    lemma_then(is, c, c2, c3, mem, 2, 1);
    lemma_x1_more(is, c, mem, 1, c1);
    lemma_x1_more(is, c, mem, 2, c2);
    lemma_ld_one(is, c, mem);
    lemma_ld_more(is, c, mem, 1, c1);
    lemma_ld_more(is, c, mem, 2, c2);
    if x6 + fs > c.m.x[7] {
        assert(c3.m.pc == bail_pc());
        return (3, c3);
    }
    assert(8 * (b + 4 + nv) == x6 + fs - mem.frames);
    assert(b + 4 + nv <= c.fr.len());
    // 3, 4, 5: the heap figure, and the frame's bytes charged.
    lemma_s_frstr(is, c3, mem, 13, 3, b);
    let c4 = exec_b(is, c3, mem, 1)->0;
    lemma_s(is, c4, mem, head[4]);
    let c5 = exec_b(is, c4, mem, 1)->0;
    let h = (c.m.x[13] - l.fb) % m64();
    assert(0 <= h < m64());
    assert(c5.m.x == c.m.x.update(16, x6 + fs).update(13, h));
    lemma_s_bc(is, c5, mem, Cond::Lo, bail_pc());
    let c6 = exec_b(is, c5, mem, 1)->0;
    lemma_then(is, c, c3, c4, mem, 3, 1);
    lemma_then(is, c, c4, c5, mem, 4, 1);
    lemma_then(is, c, c5, c6, mem, 5, 1);
    lemma_x1_more(is, c, mem, 3, c3);
    lemma_x1_more(is, c, mem, 4, c4);
    lemma_x1_more(is, c, mem, 5, c5);
    lemma_ld_more(is, c, mem, 3, c3);
    lemma_ld_more(is, c, mem, 4, c4);
    lemma_ld_more(is, c, mem, 5, c5);
    if c6.m.pc == bail_pc() {
        return (6, c6);
    }
    // 6 to 9: the site, the position, the end.
    lemma_s(is, c6, mem, head[6]);
    let c7 = exec_b(is, c6, mem, 1)->0;
    assert(c7.m.x == c6.m.x.update(11, s));
    lemma_s_frstr(is, c7, mem, 11, 0, b);
    let c8 = exec_b(is, c7, mem, 1)->0;
    lemma_s_frstr(is, c8, mem, 2, 1, b);
    let c9 = exec_b(is, c8, mem, 1)->0;
    lemma_s_frstr(is, c9, mem, 1, 2, b);
    let c10 = exec_b(is, c9, mem, 1)->0;
    lemma_then(is, c, c6, c7, mem, 6, 1);
    lemma_then(is, c, c7, c8, mem, 7, 1);
    lemma_then(is, c, c8, c9, mem, 8, 1);
    lemma_then(is, c, c9, c10, mem, 9, 1);
    assert(super::btrun::regs_ok(c10.m));
    assert(c10.fr == c.fr.update(b + 3, c.m.x[13]).update(b, s).update(b + 1, c.m.x[2]).update(b + 2, c.m.x[1]));
    assert(super::btrun::fr_at(c10, mem, 6, b, 4 + nv));
    // The snapshot, then the top.
    let (n, d) = super::btrun::lemma_snap(is, c10, mem, q + 10, 0, nv, b);
    lemma_then(is, c, c10, d, mem, 10, n);
    lemma_x1_more(is, c, mem, 6, c6);
    lemma_x1_more(is, c, mem, 7, c7);
    lemma_x1_more(is, c, mem, 8, c8);
    lemma_x1_more(is, c, mem, 9, c9);
    lemma_x1_then(is, c, c10, mem, 10, n);
    lemma_ld_more(is, c, mem, 6, c6);
    lemma_ld_more(is, c, mem, 7, c7);
    lemma_ld_more(is, c, mem, 8, c8);
    lemma_ld_more(is, c, mem, 9, c9);
    lemma_ld_then(is, c, c10, mem, 10, n);
    super::btrun::lemma_snap_len(0, nv);
    assert((head + sn).len() == 10 + 2 * nv);
    lemma_at(is, q + 10 + 2 * nv, tl, 0);
    lemma_s(is, d, mem, tl[0]);
    let e = exec_b(is, d, mem, 1)->0;
    lemma_then(is, c, d, e, mem, (10 + n) as nat, 1);
    lemma_x1_more(is, c, mem, (10 + n) as nat, d);
    lemma_ld_more(is, c, mem, (10 + n) as nat, d);
    assert(e.m.x[6] == x6 + fs);
    assert(e.fr =~= super::btrun::push_fr(c.fr, b, s, c.m.x[2], c.m.x[1], c.m.x[13], c.blk, nv));
    assert(super::btrun::regs_ok(e.m));
    ((11 + n) as nat, e)
}

// ---- JS3': BT-view's `scs_sim` from a run invariant (bt-scs-view-plan) ----

/// The block's word `i` below the stores' range (`sh.slo`: the call
/// words) is the entry's at every state of a run of certified code: a
/// `StrBlk` writes only `slo..shi` (JS1's `safe_bt`), and no other form
/// writes the block. The first part of the run invariant
/// `btnative::scs_sim`'s next clause rests on.
pub(crate) proof fn lemma_call_words_kept(
    ws: Seq<u32>,
    is: Seq<Insn>,
    fs: Seq<Facts>,
    sh: Shape,
    e: super::btcheck::BtEnv,
    c0: super::btsim::Bm,
    mem: super::btsim::BMem,
    j: nat,
    i: int,
)
    requires
        super::btcheck::cert_bt(ws, is, fs, sh),
        super::btcheck::entry_bt(c0.m, e),
        super::btsim::exec_b(is, c0, mem, j) is Some,
        0 <= i < sh.slo,
    ensures
        super::btsim::exec_b(is, c0, mem, j)->0.blk[i] == c0.blk[i],
    decreases j,
{
    if j > 0 {
        let k = (j - 1) as nat;
        super::btrun::lemma_exec_b_last(is, c0, mem, k);
        let p = super::btsim::exec_b(is, c0, mem, k)->0;
        lemma_call_words_kept(ws, is, fs, sh, e, c0, mem, k, i);
        super::btrun::lemma_exec_run(is, c0, mem, k, k);
        super::btcheck::lemma_cert_bt_safe(ws, is, fs, sh, e, c0.m, super::btrun::loads_b(is, c0, mem, k), k);
        assert(super::btcheck::safe_bt(p.m, is[p.m.pc], e, sh));
        reveal(super::btsim::step_b);
    }
}

/// `btnative::scs_sim`'s next clause from the call words kept
/// ([`lemma_call_words_kept`]): a state at the next start at a whole view
/// `v`, whose call words are the attempt's first head's `c0`, is at the
/// next start at the attempt's view `v0`. `rel_whole` reads the view
/// only through its subject, its true end (the subject's length) and the
/// call words, which pin `v`'s offset, flags (NOTEOL among them) and
/// floor to `v0`'s.
pub(crate) proof fn lemma_next_v0(
    e: super::btsim::Bm,
    wm: super::btsim::BMem,
    p: Program<u8>,
    l: BtLay,
    v: crate::vm::spec::AttemptView<u8>,
    c0: super::btsim::Bm,
    v0: crate::vm::spec::AttemptView<u8>,
    st0: Seq<ChoiceC>,
)
    requires
        super::btnative::at_next(e, super::btnative::vmem(wm, v), p, l, v),
        v.whole == wm.subj,
        super::btnative::rel_core(c0, wm, p, l, v0, st0),
        v0.whole == v0.s,
        forall|i: int| 2 <= i < 12 ==> #[trigger] e.blk[i] == c0.blk[i],
    ensures
        super::btnative::at_next(e, wm, p, l, v0),
{
    assert(super::btnative::vmem(wm, v) == wm);
    assert(e.blk[2] == c0.blk[2] && e.blk[3] == c0.blk[3] && e.blk[4] == c0.blk[4] && e.blk[5] == c0.blk[5]);
    assert(e.blk[6] == c0.blk[6] && e.blk[7] == c0.blk[7] && e.blk[8] == c0.blk[8]);
    assert(e.blk[10] == c0.blk[10] && e.blk[11] == c0.blk[11]);
    super::btnative::lemma_prefix_refl(v0.s);
}

/// `mov x1, x11` is the only form of the backtracking profile
/// (`check::wf_bt`) that writes x1 (bt-scs-view-plan, option B1): a step
/// of any other keeps it.
pub(crate) proof fn lemma_x1_kept(m: super::check::Mach, i: Insn, v: int)
    requires
        super::check::wf_bt(i),
        super::check::step(m, i, v) is Some,
        i != (Insn::Mov { d: 1, s: 11 }),
    ensures
        super::check::step(m, i, v)->0.x[1] == m.x[1],
{
    reveal(super::check::step_bt);
}

/// What JS1 gives of every state `d` of a run from `c` over `mem`, for
/// BT-view's `scs_sim` (bt-scs-view-plan, section 1): `d` is in the code,
/// reads the subject below x1 (`btrun::below_end`), x1 is at most the
/// window's length, and the call words (2..12) are `c`'s.
pub(crate) open spec fn run_ok_at(is: Seq<Insn>, d: super::btsim::Bm, c: super::btsim::Bm, mem: super::btsim::BMem) -> bool {
    &&& 0 <= d.m.pc < is.len()
    &&& super::btrun::below_end(d.m, is[d.m.pc])
    &&& d.m.x[1] <= mem.subj.len()
    &&& forall|i: int| 2 <= i < 12 ==> #[trigger] d.blk[i] == c.blk[i]
}

/// [`run_ok_at`] at every state of the run from `c` over `mem`: what
/// `btnative::lemma_search` will carry for a layout with `l.scs`.
pub(crate) open spec fn runs_ok(is: Seq<Insn>, mem: super::btsim::BMem, c: super::btsim::Bm) -> bool {
    forall|j: nat| #[trigger] super::btsim::exec_b(is, c, mem, j) is Some ==> run_ok_at(
        is,
        super::btsim::exec_b(is, c, mem, j)->0,
        c,
        mem,
    )
}

/// A state `c` of a certified run from the entry has [`runs_ok`]
/// ([`lemma_call_words_kept`], `btrun::lemma_bt_below_end`).
pub(crate) proof fn lemma_runs_ok_entry(
    ws: Seq<u32>,
    is: Seq<Insn>,
    fs: Seq<Facts>,
    sh: Shape,
    e: super::btcheck::BtEnv,
    c0: super::btsim::Bm,
    mem: super::btsim::BMem,
    i: nat,
    c: super::btsim::Bm,
)
    requires
        super::btcheck::cert_bt(ws, is, fs, sh),
        super::btcheck::entry_bt(c0.m, e),
        super::btsim::exec_b(is, c0, mem, i) == Some(c),
        e.len == mem.subj.len(),
        12 <= sh.slo,
    ensures
        runs_ok(is, mem, c),
{
    assert forall|j: nat| #[trigger] super::btsim::exec_b(is, c, mem, j) is Some implies run_ok_at(
        is,
        super::btsim::exec_b(is, c, mem, j)->0,
        c,
        mem,
    ) by {
        super::btrun::lemma_exec_b_split(is, c0, mem, i, j);
        let d = super::btsim::exec_b(is, c, mem, j)->0;
        assert(super::btsim::exec_b(is, c0, mem, i + j) == Some(d));
        super::btrun::lemma_bt_below_end(ws, is, fs, sh, e, c0, mem, i + j);
        assert forall|w: int| 2 <= w < 12 implies #[trigger] d.blk[w] == c.blk[w] by {
            lemma_call_words_kept(ws, is, fs, sh, e, c0, mem, i + j, w);
            lemma_call_words_kept(ws, is, fs, sh, e, c0, mem, i, w);
        }
    }
}

/// [`runs_ok`] holds on from any state `d` of the run, over any memory
/// that differs from `mem` in ghost words only (`btsim::lemma_exec_b_mem`):
/// the next attempt's search goes on from such a state.
pub(crate) proof fn lemma_runs_ok_from(
    is: Seq<Insn>,
    mem: super::btsim::BMem,
    m2: super::btsim::BMem,
    c: super::btsim::Bm,
    j: nat,
    d: super::btsim::Bm,
)
    requires
        runs_ok(is, mem, c),
        super::btsim::exec_b(is, c, mem, j) == Some(d),
        m2.subj == mem.subj,
        m2.cls == mem.cls,
        m2.vk == mem.vk,
        m2.fold == mem.fold,
        m2.frames == mem.frames,
    ensures
        runs_ok(is, m2, d),
{
    assert(run_ok_at(is, d, c, mem));
    assert forall|k: nat| #[trigger] super::btsim::exec_b(is, d, m2, k) is Some implies run_ok_at(
        is,
        super::btsim::exec_b(is, d, m2, k)->0,
        d,
        m2,
    ) by {
        super::btsim::lemma_exec_b_mem(is, d, mem, m2, k);
        super::btrun::lemma_exec_b_split(is, c, mem, j, k);
        assert(super::btsim::exec_b(is, c, mem, j + k) is Some);
        assert(run_ok_at(is, super::btsim::exec_b(is, c, mem, j + k)->0, c, mem));
    }
}

/// [`x12_runs`] holds on from any state `d` of the run, over any memory
/// that differs from `mem` in ghost words only, as [`lemma_runs_ok_from`].
pub(crate) proof fn lemma_x12_runs_from(
    is: Seq<Insn>,
    mem: super::btsim::BMem,
    m2: super::btsim::BMem,
    c: super::btsim::Bm,
    j: nat,
    d: super::btsim::Bm,
)
    requires
        x12_runs(is, mem, c),
        super::btsim::exec_b(is, c, mem, j) == Some(d),
        m2.subj == mem.subj,
        m2.cls == mem.cls,
        m2.vk == mem.vk,
        m2.fold == mem.fold,
        m2.frames == mem.frames,
    ensures
        x12_runs(is, m2, d),
{
    assert forall|k: nat| #[trigger] super::btsim::exec_b(is, d, m2, k) is Some implies super::btsim::exec_b(
        is,
        d,
        m2,
        k,
    )->0.m.x[12] == m2.subj.len() by {
        super::btsim::lemma_exec_b_mem(is, d, mem, m2, k);
        super::btrun::lemma_exec_b_split(is, c, mem, j, k);
        assert(super::btsim::exec_b(is, c, mem, j + k) is Some);
    }
}

// ---- JS3': a step at a narrowed view over the window ----

/// A state of a run, if any, has x1 at most `n`.
pub(crate) open spec fn x1_at(o: Option<super::btsim::Bm>, n: int) -> bool {
    match o {
        Some(d) => d.m.x[1] <= n,
        None => true,
    }
}

/// The first `j` states of the run from `c` over `mem` have x1 at most
/// `n`: what a step at a narrowed view of length `n` shows of its way,
/// for `btnative::scs_sim`'s window equality ([`lemma_way_window`]).
pub(crate) open spec fn x1_le(is: Seq<Insn>, c: super::btsim::Bm, mem: super::btsim::BMem, j: nat, n: int) -> bool {
    forall|i: nat| i < j ==> #[trigger] x1_at(super::btsim::exec_b(is, c, mem, i), n)
}

/// [`x1_le`] over a run is over its parts.
pub(crate) proof fn lemma_x1_le_then(
    is: Seq<Insn>,
    c: super::btsim::Bm,
    d: super::btsim::Bm,
    mem: super::btsim::BMem,
    j1: nat,
    j2: nat,
    n: int,
)
    requires
        x1_le(is, c, mem, j1, n),
        super::btsim::exec_b(is, c, mem, j1) == Some(d),
        x1_le(is, d, mem, j2, n),
    ensures
        x1_le(is, c, mem, j1 + j2, n),
{
    assert forall|i: nat| i < j1 + j2 implies #[trigger] x1_at(super::btsim::exec_b(is, c, mem, i), n) by {
        if i >= j1 {
            let i2 = (i - j1) as nat;
            super::btrun::lemma_exec_b_split(is, c, mem, j1, i2);
            assert(j1 + i2 == i);
            assert(x1_at(super::btsim::exec_b(is, d, mem, i2), n));
        }
    }
}

/// A state of a run, if any, has x1 equal to `n`.
pub(crate) open spec fn x1_eq(o: Option<super::btsim::Bm>, n: int) -> bool {
    match o {
        Some(d) => d.m.x[1] == n,
        None => true,
    }
}

/// Every state of the run from `c` over `mem` before the `j`th, past `c`
/// itself, has `c`'s x1 (main's (A), 2026-12-01): what a way of a
/// template an scs body may hold shows of its run up to its landing, for
/// `btnative::scs_sim`'s window equality ([`lemma_x1_kept_le`],
/// [`lemma_way_window`]). A run of one step keeps it outright.
pub(crate) open spec fn x1_kept(is: Seq<Insn>, c: super::btsim::Bm, mem: super::btsim::BMem, j: nat) -> bool {
    forall|i: nat| 0 < i < j ==> #[trigger] x1_eq(super::btsim::exec_b(is, c, mem, i), c.m.x[1])
}

/// The instructions whose head templates' ways (`btnative::lemma_head_step`)
/// are shown to keep x1 up to their landing ([`x1_kept`]): of those an
/// scs body may hold ([`scs_x`]), the control ones, the state items and
/// the local items, `Match`, and the anchors and word boundaries
/// (`btanchor`'s, which read x1 as the view's end, #2047), and the
/// conditions on the capture state, the counted groups' tests and their
/// increments (`btcond`'s and `btcount`'s, which read neither x1 nor the
/// subject, #2047), and the unnamed `(*COMMIT)`, `(*PRUNE)` and `(*SKIP)`
/// ([`cut_verb`], `btverb`'s, whose push writes frames, never x1, #2122).
/// A `RepeatOne`'s are [`reps_x1`]'s ([`lemma_scs_head_rep`]).
pub(crate) open spec fn x1_tmpl(i: Inst) -> bool {
    i is Split || i is Jump || i is Fail || i is Callout || i is SetStart || i is Save || i is Capture || i is RegSavePos
        || i is RegSet || (crate::vm::spec::local_item(i) && !(i is PropWide)) || i is Match || i is Assert || i is WordBoundary || (i is Cond
        && !crate::vm::spec::cond_r_inst(i)) || i is Repeat || i is RegIncr || (i is Backref && !i->Backref_caseless)
        || cut_verb(i)
}

/// An unnamed `(*COMMIT)`, `(*PRUNE)` or `(*SKIP)` (#2122): the verbs a
/// scan_substring's program may hold, `spec::rv_verbs`'s kinds 1 to 3.
pub(crate) open spec fn cut_verb(i: Inst) -> bool {
    i matches Inst::Verb { verb, name } && name is None && (verb == crate::vm::prog::Verb::Commit || verb
        == crate::vm::prog::Verb::Prune || verb == crate::vm::prog::Verb::Skip)
}

/// The part at `k` of a one-step lookaround (`btsim::look1_part`) whose
/// template `btlook::lemma_look_step` shows to keep x1 up to its landing
/// ([`x1_kept`]): a lookahead's start, which reads the subject below x1,
/// the view's end, as the state model's `spec::look1_holds` reads the
/// view in force, and the `LookEnd` (#2047); and a lookbehind's start
/// but one with the wide guard (`btlookn::look1_wide`, whose proof does
/// not carry x1; #2108), which reads the units below the position, at or
/// above the floor the cut view keeps (`spec_scs::cut_scs`).
pub(crate) open spec fn x1_look(p: Program<u8>, k: int) -> bool {
    super::btsim::look1_part(p, k) && (crate::vm::spec_scs::ahead_inst(p.insts@[k]) || p.insts@[k] is LookEnd
        || !super::btlookn::look1_wide(p, k))
}

/// `btnative::reps_sim` with [`x1_kept`] up to each way's landing, but
/// for a `\R` repeat's (`btnlrep`'s templates): what `btrep::lemma_reps_sim`
/// shows too (main's (A)).
pub(crate) open spec fn reps_x1(
    is: Seq<Insn>,
    mem: super::btsim::BMem,
    p: Program<u8>,
    l: BtLay,
    v: crate::vm::spec::AttemptView<u8>,
) -> bool {
    &&& forall|c: super::btsim::Bm, cfg: crate::vm::spec::Config, st: Seq<crate::vm::spec::ChoiceC>, f: nat|
        #[trigger] super::btnative::at_head(c, mem, p, l, v, cfg, st, f) && p.insts@[cfg.pc] is RepeatOne && !(
        p.insts@[cfg.pc + 1] is AnyNewline) && !(p.insts@[cfg.pc + 1] is NlWide) && !(p.insts@[cfg.pc + 1] is ExtGrapheme) && !(p.insts@[cfg.pc + 1] is Literal)
            && !(p.insts@[cfg.pc + 1] is PropWide) ==> exists|w: super::btnative::Way|
            #[trigger] super::btnative::way_ok(is, mem, p, l, v, c, w, super::btnative::run_t(p, l, v, mem, cfg, st, f))
                && (l.bail ==> super::btnative::way_reads(p, v, w, super::btutf::reads_ascii(p, v, cfg, st, f)))
                && x1_kept(is, c, mem, w.j)
    &&& forall|c: super::btsim::Bm, st: Seq<crate::vm::spec::ChoiceC>, x: crate::vm::spec::Config, aux: int, f: nat|
        #[trigger] super::btnative::at_resume_rep(c, mem, p, l, v, st, x, aux, f) && !(p.insts@[x.pc + 1] is AnyNewline)
            && !(p.insts@[x.pc + 1] is NlWide) && !(p.insts@[x.pc + 1] is ExtGrapheme) && !(p.insts@[x.pc + 1] is Literal) ==> exists|w: super::btnative::Way|
            #[trigger] super::btnative::way_ok(
                is,
                mem,
                p,
                l,
                v,
                c,
                w,
                super::btnative::back_t(p, l, v, mem, st.push(crate::vm::spec::ChoiceC::Rep(x, aux)), f),
            ) && (l.bail ==> super::btnative::way_reads(
                p,
                v,
                w,
                super::btutf::reads_back(p, v, st.push(crate::vm::spec::ChoiceC::Rep(x, aux)), f),
            )) && x1_kept(is, c, mem, w.j)
}

/// [`x1_kept`] over a run is over its parts: the composition lemma.
pub(crate) proof fn lemma_x1_then(
    is: Seq<Insn>,
    c: super::btsim::Bm,
    d: super::btsim::Bm,
    mem: super::btsim::BMem,
    j1: nat,
    j2: nat,
)
    requires
        x1_kept(is, c, mem, j1),
        super::btsim::exec_b(is, c, mem, j1) == Some(d),
        d.m.x[1] == c.m.x[1],
        x1_kept(is, d, mem, j2),
    ensures
        x1_kept(is, c, mem, j1 + j2),
{
    assert forall|i: nat| 0 < i < j1 + j2 implies #[trigger] x1_eq(super::btsim::exec_b(is, c, mem, i), c.m.x[1]) by {
        if i >= j1 {
            let i2 = (i - j1) as nat;
            super::btrun::lemma_exec_b_split(is, c, mem, j1, i2);
            assert(j1 + i2 == i);
            if i2 == 0 {
                assert(super::btsim::exec_b(is, d, mem, 0) == Some(d));
            } else {
                assert(x1_eq(super::btsim::exec_b(is, d, mem, i2), d.m.x[1]));
            }
        }
    }
}

/// [`x1_kept`] one state further: the state reached keeps `c`'s x1.
pub(crate) proof fn lemma_x1_more(is: Seq<Insn>, c: super::btsim::Bm, mem: super::btsim::BMem, j: nat, d: super::btsim::Bm)
    requires
        x1_kept(is, c, mem, j),
        super::btsim::exec_b(is, c, mem, j) == Some(d),
        d.m.x[1] == c.m.x[1],
    ensures
        x1_kept(is, c, mem, j + 1),
{
    lemma_x1_then(is, c, d, mem, j, 1);
}

/// A state of a run, if any, loads nothing from the subject: what a
/// template that puts back a longer end in x1 shows of its run past it
/// ([`ld_free`]).
pub(crate) open spec fn no_ld(is: Seq<Insn>, o: Option<super::btsim::Bm>) -> bool {
    match o {
        Some(d) => 0 <= d.m.pc < is.len() ==> !(is[d.m.pc] is LdrbSubject) && !(is[d.m.pc] is LdrQ),
        None => true,
    }
}

/// The first `j` states of the run from `c` over `mem` load nothing from
/// the subject ([`no_ld`]): `btrun::loads_in` at every view
/// ([`lemma_ld_loads`]), for `btnative::scs_sim`'s window equality of the
/// send, which raises x1 past the view before its landing.
pub(crate) open spec fn ld_free(is: Seq<Insn>, c: super::btsim::Bm, mem: super::btsim::BMem, j: nat) -> bool {
    forall|i: nat| i < j ==> #[trigger] no_ld(is, super::btsim::exec_b(is, c, mem, i))
}

/// [`ld_free`] over a run is over its parts.
pub(crate) proof fn lemma_ld_then(
    is: Seq<Insn>,
    c: super::btsim::Bm,
    d: super::btsim::Bm,
    mem: super::btsim::BMem,
    j1: nat,
    j2: nat,
)
    requires
        ld_free(is, c, mem, j1),
        super::btsim::exec_b(is, c, mem, j1) == Some(d),
        ld_free(is, d, mem, j2),
    ensures
        ld_free(is, c, mem, j1 + j2),
{
    assert forall|i: nat| i < j1 + j2 implies #[trigger] no_ld(is, super::btsim::exec_b(is, c, mem, i)) by {
        if i >= j1 {
            let i2 = (i - j1) as nat;
            super::btrun::lemma_exec_b_split(is, c, mem, j1, i2);
            assert(j1 + i2 == i);
            assert(no_ld(is, super::btsim::exec_b(is, d, mem, i2)));
        }
    }
}

/// [`ld_free`] one state further: the state reached loads nothing.
pub(crate) proof fn lemma_ld_more(is: Seq<Insn>, c: super::btsim::Bm, mem: super::btsim::BMem, j: nat, d: super::btsim::Bm)
    requires
        ld_free(is, c, mem, j),
        super::btsim::exec_b(is, c, mem, j) == Some(d),
        no_ld(is, Some(d)),
    ensures
        ld_free(is, c, mem, j + 1),
{
    assert forall|i: nat| i < j + 1 implies #[trigger] no_ld(is, super::btsim::exec_b(is, c, mem, i)) by {
        if i < j {
            assert(no_ld(is, super::btsim::exec_b(is, c, mem, i)));
        }
    }
}

/// The first state of a run loads nothing: [`ld_free`] of one step.
pub(crate) proof fn lemma_ld_one(is: Seq<Insn>, c: super::btsim::Bm, mem: super::btsim::BMem)
    requires
        no_ld(is, Some(c)),
    ensures
        ld_free(is, c, mem, 1),
{
    assert(super::btsim::exec_b(is, c, mem, 0) == Some(c));
    assert forall|i: nat| i < 1 implies #[trigger] no_ld(is, super::btsim::exec_b(is, c, mem, i)) by {
        assert(i == 0);
    }
}

/// A run that loads nothing reads the subject within any view
/// (`btrun::loads_in`).
pub(crate) proof fn lemma_ld_loads(is: Seq<Insn>, c: super::btsim::Bm, mem: super::btsim::BMem, j: nat)
    requires
        ld_free(is, c, mem, j),
    ensures
        super::btrun::loads_in(is, c, mem, j),
{
    assert forall|i: nat| i < j implies super::btrun::load_ok(is, #[trigger] super::btsim::exec_b(is, c, mem, i), mem) by {
        assert(no_ld(is, super::btsim::exec_b(is, c, mem, i)));
    }
}

/// `btrun::reach29` with [`x1_kept`] up to the state reached: what a local
/// item's unit tests show of their runs (main's (A)).
pub(crate) open spec fn reach29x(is: Seq<Insn>, c: super::btsim::Bm, mem: super::btsim::BMem, to: int, pos: int) -> bool {
    exists|k: nat|
        #[trigger] super::btsim::exec_b(is, c, mem, k) matches Some(d) && d.m.pc == to && d.m.x[2] == pos
            && super::btrun::kept29(d, c) && x1_kept(is, c, mem, k)
}

/// `btrun::reach29_any` with [`x1_kept`] up to the state reached.
pub(crate) open spec fn reach29x_any(is: Seq<Insn>, c: super::btsim::Bm, mem: super::btsim::BMem, to: int) -> bool {
    exists|k: nat|
        #[trigger] super::btsim::exec_b(is, c, mem, k) matches Some(d) && d.m.pc == to && super::btrun::kept29(d, c)
            && x1_kept(is, c, mem, k)
}

/// `c` reaches where it is ([`reach29x`], [`reach29x_any`]).
pub(crate) proof fn lemma_r29x_here(is: Seq<Insn>, c: super::btsim::Bm, mem: super::btsim::BMem)
    requires
        super::btrun::regs_ok(c.m),
    ensures
        reach29x(is, c, mem, c.m.pc, c.m.x[2]),
        reach29x_any(is, c, mem, c.m.pc),
{
    assert(super::btsim::exec_b(is, c, mem, 0) == Some(c));
    assert(x1_kept(is, c, mem, 0));
}

/// The run's state `k` steps on, [`x1_kept`] and `kept29` of `c`:
/// reaching `to` at `pos` from there is reaching it from `c`.
pub(crate) proof fn lemma_r29x_after(
    is: Seq<Insn>,
    c: super::btsim::Bm,
    d: super::btsim::Bm,
    mem: super::btsim::BMem,
    k: nat,
    to: int,
    pos: int,
)
    requires
        super::btsim::exec_b(is, c, mem, k) == Some(d),
        super::btrun::kept29(d, c),
        x1_kept(is, c, mem, k),
        reach29x(is, d, mem, to, pos),
    ensures
        reach29x(is, c, mem, to, pos),
{
    let j = choose|j: nat|
        #[trigger] super::btsim::exec_b(is, d, mem, j) matches Some(e) && e.m.pc == to && e.m.x[2] == pos
            && super::btrun::kept29(e, d) && x1_kept(is, d, mem, j);
    super::btrun::lemma_exec_b_split(is, c, mem, k, j);
    let e = super::btsim::exec_b(is, d, mem, j)->0;
    assert(d.m.x[1] == c.m.x[1]);
    lemma_x1_then(is, c, d, mem, k, j);
    assert(super::btsim::exec_b(is, c, mem, k + j) == Some(e));
    assert(super::btrun::kept29(e, c));
}

/// [`lemma_r29x_after`] for [`reach29x_any`].
pub(crate) proof fn lemma_r29x_any_after(
    is: Seq<Insn>,
    c: super::btsim::Bm,
    d: super::btsim::Bm,
    mem: super::btsim::BMem,
    k: nat,
    to: int,
)
    requires
        super::btsim::exec_b(is, c, mem, k) == Some(d),
        super::btrun::kept29(d, c),
        x1_kept(is, c, mem, k),
        reach29x_any(is, d, mem, to),
    ensures
        reach29x_any(is, c, mem, to),
{
    let j = choose|j: nat|
        #[trigger] super::btsim::exec_b(is, d, mem, j) matches Some(e) && e.m.pc == to && super::btrun::kept29(e, d)
            && x1_kept(is, d, mem, j);
    super::btrun::lemma_exec_b_split(is, c, mem, k, j);
    let e = super::btsim::exec_b(is, d, mem, j)->0;
    assert(d.m.x[1] == c.m.x[1]);
    lemma_x1_then(is, c, d, mem, k, j);
    assert(super::btsim::exec_b(is, c, mem, k + j) == Some(e));
    assert(super::btrun::kept29(e, c));
}

/// [`lemma_r29x_after`] one step on.
pub(crate) proof fn lemma_r1x(
    is: Seq<Insn>,
    c: super::btsim::Bm,
    d: super::btsim::Bm,
    mem: super::btsim::BMem,
    to: int,
    pos: int,
)
    requires
        super::btsim::exec_b(is, c, mem, 1) == Some(d),
        super::btrun::kept29(d, c),
        reach29x(is, d, mem, to, pos),
    ensures
        reach29x(is, c, mem, to, pos),
{
    lemma_r29x_after(is, c, d, mem, 1, to, pos);
}

/// Reaching `at` with x1 kept, then one step that writes no x1 to `e`,
/// `kept29` of `c`: reaching `e`'s place ([`reach29x`]).
pub(crate) proof fn lemma_r29x_step(
    is: Seq<Insn>,
    c: super::btsim::Bm,
    mem: super::btsim::BMem,
    j: nat,
    d: super::btsim::Bm,
    e: super::btsim::Bm,
)
    requires
        super::btsim::exec_b(is, c, mem, j) == Some(d),
        x1_kept(is, c, mem, j),
        d.m.x[1] == c.m.x[1],
        super::btsim::exec_b(is, d, mem, 1) == Some(e),
        super::btrun::kept29(e, c),
    ensures
        reach29x(is, c, mem, e.m.pc, e.m.x[2]),
{
    super::btrun::lemma_exec_b_split(is, c, mem, j, 1);
    lemma_x1_more(is, c, mem, j, d);
    assert(super::btsim::exec_b(is, c, mem, j + 1) == Some(e));
}

/// Reaching `at` (an `add x2, x2, #1`) at the position below the length,
/// the code reaches `at + 1` one unit on (`btrun::reach_add2` with x1
/// kept).
pub(crate) proof fn lemma_reach_add2x(is: Seq<Insn>, c: super::btsim::Bm, mem: super::btsim::BMem, at: int, to: int)
    requires
        reach29x(is, c, mem, at, c.m.x[2]),
        0 <= at < is.len(),
        is[at] == Insn::AddX2,
        to == at + 1,
        c.m.x[2] < c.m.x[1],
        super::btrun::regs_ok(c.m),
    ensures
        reach29x(is, c, mem, to, c.m.x[2] + 1),
{
    reveal(super::btsim::step_b);
    let x2 = c.m.x[2];
    let j = choose|j: nat|
        #[trigger] super::btsim::exec_b(is, c, mem, j) matches Some(d) && d.m.pc == at && d.m.x[2] == x2
            && super::btrun::kept29(d, c) && x1_kept(is, c, mem, j);
    let d = super::btsim::exec_b(is, c, mem, j)->0;
    super::btrun::lemma_exec_b_one(is, d, mem);
    let e = super::btsim::exec_b(is, d, mem, 1)->0;
    assert(d.m.x[1] == c.m.x[1]);
    assert(e.m.x == d.m.x.update(2, x2 + 1)) by {
        vstd::arithmetic::div_mod::lemma_small_mod((x2 + 1) as nat, super::check::m64() as nat);
    }
    assert(super::btrun::kept29(e, c));
    lemma_r29x_step(is, c, mem, j, d, e);
}

/// Reaching `at` (a `b to`), the code reaches `to` (`btrun::reach_b` with
/// x1 kept).
pub(crate) proof fn lemma_reach_bx(is: Seq<Insn>, c: super::btsim::Bm, mem: super::btsim::BMem, at: int, to: int)
    requires
        reach29x(is, c, mem, at, c.m.x[2]),
        0 <= at < is.len(),
        is[at] == (Insn::B { imm: super::sim::rel26(at, to) }),
        super::check::simm(super::sim::rel26(at, to), 26) == to - at,
    ensures
        reach29x(is, c, mem, to, c.m.x[2]),
{
    reveal(super::btsim::step_b);
    let x2 = c.m.x[2];
    let j = choose|j: nat|
        #[trigger] super::btsim::exec_b(is, c, mem, j) matches Some(d) && d.m.pc == at && d.m.x[2] == x2
            && super::btrun::kept29(d, c) && x1_kept(is, c, mem, j);
    let d = super::btsim::exec_b(is, c, mem, j)->0;
    super::btrun::lemma_exec_b_one(is, d, mem);
    let e = super::btsim::exec_b(is, d, mem, 1)->0;
    assert(e.m.x == d.m.x && e.m.pc == to);
    assert(super::btrun::kept29(e, c));
    lemma_r29x_step(is, c, mem, j, d, e);
}

/// [`reach29x`] is `btrun::reach29`.
pub(crate) proof fn lemma_r29x_r29(is: Seq<Insn>, c: super::btsim::Bm, mem: super::btsim::BMem, to: int, pos: int)
    requires
        reach29x(is, c, mem, to, pos),
    ensures
        super::btrun::reach29(is, c, mem, to, pos),
{
    let k = choose|k: nat|
        #[trigger] super::btsim::exec_b(is, c, mem, k) matches Some(d) && d.m.pc == to && d.m.x[2] == pos
            && super::btrun::kept29(d, c) && x1_kept(is, c, mem, k);
    assert(super::btsim::exec_b(is, c, mem, k) matches Some(d) && d.m.pc == to && d.m.x[2] == pos && super::btrun::kept29(
        d,
        c,
    ));
}

/// [`reach29x_any`] is `btrun::reach29_any`.
pub(crate) proof fn lemma_r29x_any_r29(is: Seq<Insn>, c: super::btsim::Bm, mem: super::btsim::BMem, to: int)
    requires
        reach29x_any(is, c, mem, to),
    ensures
        super::btrun::reach29_any(is, c, mem, to),
{
    let k = choose|k: nat|
        #[trigger] super::btsim::exec_b(is, c, mem, k) matches Some(d) && d.m.pc == to && super::btrun::kept29(d, c)
            && x1_kept(is, c, mem, k);
    assert(super::btsim::exec_b(is, c, mem, k) matches Some(d) && d.m.pc == to && super::btrun::kept29(d, c));
}

/// [`x1_kept`] of a run is [`x1_le`] of any bound of `c`'s x1.
pub(crate) proof fn lemma_x1_kept_le(is: Seq<Insn>, c: super::btsim::Bm, mem: super::btsim::BMem, j: nat, n: int)
    requires
        x1_kept(is, c, mem, j),
        c.m.x[1] <= n,
    ensures
        x1_le(is, c, mem, j, n),
{
    assert forall|i: nat| i < j implies #[trigger] x1_at(super::btsim::exec_b(is, c, mem, i), n) by {
        if i == 0 {
            assert(super::btsim::exec_b(is, c, mem, 0) == Some(c));
        } else {
            assert(x1_eq(super::btsim::exec_b(is, c, mem, i), c.m.x[1]));
        }
    }
}

/// A step of the code that is no `mov x1, x11` keeps x1
/// ([`lemma_x1_kept`] over `btsim::step_b`): the leaf of a way's
/// [`x1_le`].
pub(crate) proof fn lemma_step_x1(c: super::btsim::Bm, i: Insn, mem: super::btsim::BMem)
    requires
        super::check::wf_bt(i),
        super::btsim::step_b(c, i, mem) is Some,
        i != (Insn::Mov { d: 1, s: 11 }),
    ensures
        super::btsim::step_b(c, i, mem)->0.m.x[1] == c.m.x[1],
{
    reveal(super::btsim::step_b);
    lemma_x1_kept(c.m, i, super::btsim::loaded_b(c, i, mem));
}

/// A run that reaches a state reached every state before it.
proof fn lemma_exec_some(is: Seq<Insn>, c: super::btsim::Bm, mem: super::btsim::BMem, i: nat, j: nat)
    requires
        i <= j,
        super::btsim::exec_b(is, c, mem, j) is Some,
    ensures
        super::btsim::exec_b(is, c, mem, i) is Some,
{
    super::btrun::lemma_exec_b_split(is, c, mem, i, (j - i) as nat);
    assert(i + (j - i) as nat == j);
}

/// The first `k` steps of a way at the view `v` ([`x1_le`] its length)
/// from a state `c` the attempt's run over the window reaches
/// ([`runs_ok`]) run alike over the window and over the view's memory
/// (`btrun::lemma_exec_b_view`, from JS1's reads below x1).
proof fn lemma_way_window_k(
    is: Seq<Insn>,
    wm: super::btsim::BMem,
    c0: super::btsim::Bm,
    i0: nat,
    c: super::btsim::Bm,
    v: crate::vm::spec::AttemptView<u8>,
    j: nat,
    k: nat,
)
    requires
        runs_ok(is, wm, c0),
        super::btsim::exec_b(is, c0, wm, i0) == Some(c),
        super::btrun::view_mem(wm, super::btnative::vmem(wm, v)),
        super::btsim::exec_b(is, c, super::btnative::vmem(wm, v), j) is Some,
        x1_le(is, c, super::btnative::vmem(wm, v), j, v.s.len() as int),
        k <= j,
    ensures
        forall|i: nat|
            i <= k ==> #[trigger] super::btsim::exec_b(is, c, wm, i) == super::btsim::exec_b(
                is,
                c,
                super::btnative::vmem(wm, v),
                i,
            ),
    decreases k,
{
    let vm = super::btnative::vmem(wm, v);
    if k > 0 {
        lemma_way_window_k(is, wm, c0, i0, c, v, j, (k - 1) as nat);
        assert forall|i: nat| i < k implies super::btrun::view_ok(is, #[trigger] super::btsim::exec_b(is, c, wm, i), vm) by {
            assert(super::btsim::exec_b(is, c, wm, i) == super::btsim::exec_b(is, c, vm, i));
            lemma_exec_some(is, c, vm, i, j);
            let d = super::btsim::exec_b(is, c, vm, i)->0;
            assert(x1_at(super::btsim::exec_b(is, c, vm, i), v.s.len() as int));
            super::btrun::lemma_exec_b_split(is, c0, wm, i0, i);
            assert(super::btsim::exec_b(is, c0, wm, i0 + i) == Some(d));
            assert(run_ok_at(is, d, c0, wm));
        }
        super::btrun::lemma_exec_b_view(is, c, wm, vm, k);
    }
}

/// A way at the view `v` ([`x1_le`] its length) from a state `c` the
/// attempt's run over the window reaches ([`runs_ok`]) is also the run
/// over the window: `btnative::scs_sim`'s window equality, from a way's
/// x1 bound.
pub(crate) proof fn lemma_way_window(
    is: Seq<Insn>,
    wm: super::btsim::BMem,
    c0: super::btsim::Bm,
    i0: nat,
    c: super::btsim::Bm,
    v: crate::vm::spec::AttemptView<u8>,
    j: nat,
    e: super::btsim::Bm,
)
    requires
        runs_ok(is, wm, c0),
        super::btsim::exec_b(is, c0, wm, i0) == Some(c),
        v.whole == wm.subj,
        super::btnative::prefix_of(v.s, v.whole),
        super::btsim::exec_b(is, c, super::btnative::vmem(wm, v), j) == Some(e),
        x1_le(is, c, super::btnative::vmem(wm, v), j, v.s.len() as int),
    ensures
        super::btsim::exec_b(is, c, wm, j) == Some(e),
{
    reveal(super::btnative::prefix_of);
    assert(super::btrun::view_mem(wm, super::btnative::vmem(wm, v)));
    lemma_way_window_k(is, wm, c0, i0, c, v, j, j);
}

/// `btnative::scs_sim`'s head clause at an ordinary template that keeps
/// x1 ([`x1_tmpl`], or a one-step lookahead's part, [`x1_look`]), at any
/// view of the window: `lemma_head_step`'s way
/// over the view's memory, which is the run over the window too
/// ([`lemma_way_window`], from its [`x1_kept`] and x1 at the view's
/// length, `rel_core`'s).
pub(crate) proof fn lemma_scs_head_ord(
    is: Seq<Insn>,
    wm: super::btsim::BMem,
    c0: super::btsim::Bm,
    i0: nat,
    p: Program<u8>,
    l: BtLay,
    c: super::btsim::Bm,
    v: crate::vm::spec::AttemptView<u8>,
    cfg: crate::vm::spec::Config,
    st: Seq<crate::vm::spec::ChoiceC>,
    f: nat,
) -> (w: super::btnative::Way)
    requires
        super::btsim::bt_code(is, p, l),
        l.scs,
        runs_ok(is, wm, c0),
        super::btsim::exec_b(is, c0, wm, i0) == Some(c),
        super::btnative::at_head(c, super::btnative::vmem(wm, v), p, l, v, cfg, st, f),
        v.whole == wm.subj,
        x1_tmpl(p.insts@[cfg.pc]) || x1_look(p, cfg.pc) || x1_grp(p, l, cfg.pc),
        !(p.insts@[cfg.pc] matches Inst::Jump(tt) && tt == cfg.pc + 1 && l.chg[cfg.pc] == 0),
        !(p.insts@[cfg.pc] is Callout && l.chg[cfg.pc] == 0),
    ensures
        super::btnative::way_ok(
            is,
            super::btnative::vmem(wm, v),
            p,
            l,
            v,
            c,
            w,
            super::btnative::run_t(p, l, v, super::btnative::vmem(wm, v), cfg, st, f),
        ),
        super::btsim::exec_b(is, c, wm, w.j) == Some(w.e),
        l.bail ==> super::btnative::way_reads(p, v, w, super::btutf::reads_ascii(p, v, cfg, st, f)),
{
    let vm = super::btnative::vmem(wm, v);
    let w = super::btnative::lemma_head_step(is, vm, p, l, v, c, cfg, st, f);
    lemma_x1_kept_le(is, c, vm, w.j, v.s.len() as int);
    lemma_way_window(is, wm, c0, i0, c, v, w.j, w.e);
    w
}

/// `btnative::scs_sim`'s head clause at a `RepeatOne` but a `\R` one, at
/// any view of the window: [`reps_x1`]'s way over the view's memory
/// (`btrep::lemma_reps_x1`), which is the run over the window too.
pub(crate) proof fn lemma_scs_head_rep(
    is: Seq<Insn>,
    wm: super::btsim::BMem,
    c0: super::btsim::Bm,
    i0: nat,
    p: Program<u8>,
    l: BtLay,
    c: super::btsim::Bm,
    v: crate::vm::spec::AttemptView<u8>,
    cfg: crate::vm::spec::Config,
    st: Seq<crate::vm::spec::ChoiceC>,
    f: nat,
) -> (w: super::btnative::Way)
    requires
        super::btsim::bt_code(is, p, l),
        runs_ok(is, wm, c0),
        super::btsim::exec_b(is, c0, wm, i0) == Some(c),
        super::btnative::at_head(c, super::btnative::vmem(wm, v), p, l, v, cfg, st, f),
        v.whole == wm.subj,
        p.insts@[cfg.pc] is RepeatOne,
        !(p.insts@[cfg.pc + 1] is AnyNewline),
        !(p.insts@[cfg.pc + 1] is NlWide),
        !(p.insts@[cfg.pc + 1] is ExtGrapheme),
        !(p.insts@[cfg.pc + 1] is Literal),
        !(p.insts@[cfg.pc + 1] is PropWide),
    ensures
        super::btnative::way_ok(
            is,
            super::btnative::vmem(wm, v),
            p,
            l,
            v,
            c,
            w,
            super::btnative::run_t(p, l, v, super::btnative::vmem(wm, v), cfg, st, f),
        ),
        super::btsim::exec_b(is, c, wm, w.j) == Some(w.e),
        l.bail ==> super::btnative::way_reads(p, v, w, super::btutf::reads_ascii(p, v, cfg, st, f)),
{
    let vm = super::btnative::vmem(wm, v);
    super::btrep::lemma_reps_x1(is, vm, p, l, v);
    let w = choose|w: super::btnative::Way|
        #[trigger] super::btnative::way_ok(is, vm, p, l, v, c, w, super::btnative::run_t(p, l, v, vm, cfg, st, f))
            && (l.bail ==> super::btnative::way_reads(p, v, w, super::btutf::reads_ascii(p, v, cfg, st, f)))
            && x1_kept(is, c, vm, w.j);
    lemma_x1_kept_le(is, c, vm, w.j, v.s.len() as int);
    lemma_way_window(is, wm, c0, i0, c, v, w.j, w.e);
    w
}

/// `btnative::scs_sim`'s back clause with a choice point's frame on top
/// (`ChoiceC::At`), or a repeat's but a `\R` one's, at any view of the
/// window: `lemma_back_step`'s way over the view's memory, which is the
/// run over the window too.
pub(crate) proof fn lemma_scs_back_ord(
    is: Seq<Insn>,
    wm: super::btsim::BMem,
    c0: super::btsim::Bm,
    i0: nat,
    p: Program<u8>,
    l: BtLay,
    c: super::btsim::Bm,
    v: crate::vm::spec::AttemptView<u8>,
    st: Seq<crate::vm::spec::ChoiceC>,
    f: nat,
) -> (w: super::btnative::Way)
    requires
        super::btsim::bt_code(is, p, l),
        super::btnative::reps_all(is, wm, p, l),
        runs_ok(is, wm, c0),
        super::btsim::exec_b(is, c0, wm, i0) == Some(c),
        super::btnative::at_back(c, super::btnative::vmem(wm, v), p, l, v, st, f),
        v.whole == wm.subj,
        st.len() >= 1,
        st.last() is At || (st.last() matches crate::vm::spec::ChoiceC::Rep(y, _) && y.pc >= 0 && !(p.insts@[y.pc
            + 1] is AnyNewline) && !(p.insts@[y.pc + 1] is NlWide) && !(p.insts@[y.pc + 1] is ExtGrapheme) && !(p.insts@[y.pc + 1] is Literal)),
    ensures
        super::btnative::way_ok(
            is,
            super::btnative::vmem(wm, v),
            p,
            l,
            v,
            c,
            w,
            super::btnative::back_t(p, l, v, super::btnative::vmem(wm, v), st, f),
        ),
        super::btsim::exec_b(is, c, wm, w.j) == Some(w.e),
        l.bail ==> super::btnative::way_reads(p, v, w, super::btutf::reads_back(p, v, st, f)),
{
    let vm = super::btnative::vmem(wm, v);
    // `reps_all` at the window's own last mark.
    assert(super::btnative::mlast(vm, wm.last) == vm);
    assert(super::btnative::reps_sim(is, super::btnative::mlast(vm, wm.last), p, l, v));
    assert(super::btnative::reps_sim(is, vm, p, l, v));
    let w = super::btnative::lemma_back_step(is, vm, p, l, v, c, st, f);
    lemma_x1_kept_le(is, c, vm, w.j, v.s.len() as int);
    lemma_way_window(is, wm, c0, i0, c, v, w.j, w.e);
    w
}

/// `btnative::scs_sim`'s back clause with a restore marker on top
/// ([`rs_fr`]), at any view of the window: the backtrack routine's pop
/// (`btrun::lemma_back`, x1 kept, so the run over the window too), then
/// the restore site's resume ([`lemma_rs_resume`]), which puts back a
/// longer end in x1 but loads nothing from the subject ([`ld_free`]),
/// so that its run over the view's memory is the run over the window
/// (`btrun::lemma_way_loads`). The call's NOTEOL and x12 are as
/// [`lemma_scs_head_end`]'s.
pub(crate) proof fn lemma_scs_back_rs(
    is: Seq<Insn>,
    wm: super::btsim::BMem,
    c0: super::btsim::Bm,
    i0: nat,
    p: Program<u8>,
    l: BtLay,
    c: super::btsim::Bm,
    v: crate::vm::spec::AttemptView<u8>,
    st: Seq<crate::vm::spec::ChoiceC>,
    f: nat,
) -> (w: super::btnative::Way)
    requires
        super::btsim::bt_code(is, p, l),
        l.scs,
        runs_ok(is, wm, c0),
        x12_runs(is, wm, c0),
        super::btsim::exec_b(is, c0, wm, i0) == Some(c),
        super::btnative::at_back(c, super::btnative::vmem(wm, v), p, l, v, st, f),
        v.whole == wm.subj,
        st.len() >= 1,
        rs_fr(l, st.last()),
        c0.blk[super::btenc::B_NOTEOL as int] == 0,
        wm.subj.len() < 0x8000_0000_0000_0000,
        wm.subj.len() < usize::MAX,
    ensures
        super::btnative::way_ok(
            is,
            super::btnative::vmem(wm, v),
            p,
            l,
            v,
            c,
            w,
            super::btnative::back_t(p, l, v, super::btnative::vmem(wm, v), st, f),
        ),
        super::btsim::exec_b(is, c, wm, w.j) == Some(w.e),
        l.bail ==> super::btnative::way_reads(p, v, w, super::btutf::reads_back(p, v, st, f)),
{
    let vm = super::btnative::vmem(wm, v);
    assert(l.scs ==> scs_adm(p, l));
    reveal(scs_adm);
    crate::vm::spec_scs::lemma_scs_prog(p);
    let fw = super::btnative::fw_l(l);
    let b = st.len() * fw;
    super::btnative::lemma_fw(l, st.len() as int);
    assert(8 * c.fr.len() >= 8 * b);
    assert forall|s: int| 0 <= s < super::btsim::nsites(l) implies super::btrun::place(#[trigger] l.res[s]) by {
        assert(0 <= l.sitek[s] < p.insts@.len());
    }
    // The pop, over the window too (x1 kept).
    let (j, d) = super::btrun::lemma_back(is, c, vm, l, b);
    lemma_x1_kept_le(is, c, vm, j, v.s.len() as int);
    lemma_way_window(is, wm, c0, i0, c, v, j, d);
    if d.m.pc == bail_pc() {
        return super::btnative::Way { j, e: d, nx: super::btnative::Nx::Bail };
    }
    let t = b - fw;
    assert(t == (st.len() - 1) * fw);
    super::btnative::lemma_stack_pop(c.fr, p, l, st);
    let top = st.last();
    let rest = st.drop_last();
    let y = crate::vm::spec::snap(top);
    assert(crate::vm::spec_scs::is_restore(top));
    assert(top == ChoiceC::Mark(y, crate::vm::spec::MarkKind::Look));
    assert(super::btnative::frame_enc(c.fr, t, p, l, top));
    assert(rs_enc(c.fr, t, p, l, y));
    let s = c.fr[t];
    assert(s == rsite(l));
    vstd::arithmetic::div_mod::lemma_small_mod(s as nat, 0x1_0000_0000nat);
    let k = l.sitek[s];
    assert(0 <= k < p.insts@.len() && p.insts@[k] is Match);
    let q = l.res[s];
    assert(l.site[k] == s);
    assert(at_code(is, q, super::btsim::resume_insns(p, l, k)));
    reveal(super::btsim::resume_insns);
    reveal(super::btnapl::lres_insns);
    assert(super::btsim::resume_insns(p, l, k) == rs_res_insns(l, q));
    lemma_rs_res_len(l, q);
    assert(is.len() <= 0x3_FFFF);
    // The backtrack routine is after the templates.
    let n = p.insts@.len() as int;
    super::btnative::lemma_heads_ge(is, p, l, n - 1);
    lemma_back_after(is, p, l, n - 1);
    assert(8 <= l.back);
    super::btnative::lemma_core_pop(c, d, vm, p, l, v, st);
    // The call's NOTEOL and x12: every reached state's.
    super::btrun::lemma_exec_b_split(is, c0, wm, i0, j);
    assert(super::btsim::exec_b(is, c0, wm, i0 + j) == Some(d));
    assert(run_ok_at(is, d, c0, wm));
    assert(d.blk[super::btenc::B_NOTEOL as int] == 0);
    assert(d.m.x[12] == v.whole.len());
    assert(d.m.x[14] == y.pos);
    lemma_rs_inv_rel(l, v, st);
    assert(rest.push(top) =~= st);
    let w1 = lemma_rs_resume(is, vm, p, l, v, d, rest, y, f, q);
    let tb = super::btnative::back_t(p, l, v, vm, st, f);
    let w = super::btnative::lemma_way_after(is, vm, p, l, v, c, d, j, w1, tb);
    // BT-scs-u part b: the reads below the marker over the view it puts
    // back give those of backtracking onto it.
    if l.bail && !(w.nx is Bail || w.nx is B3) {
        super::btutf_scs::lemma_back_markers(p, v, st, f);
    }
    // The resume's run over the window: it loads nothing.
    reveal(super::btnative::prefix_of);
    assert(super::btrun::view_mem(wm, vm));
    lemma_ld_loads(is, d, vm, w1.j);
    super::btrun::lemma_way_loads(is, d, wm, vm, w1.j, w1.e);
    super::btrun::lemma_then(is, c, d, w1.e, wm, j, w1.j);
    super::btrun::lemma_then(is, c, d, w1.e, vm, j, w1.j);
    w
}

/// `btnative::scs_sim`'s back clause with a closed frame
/// (`btnapl::closed_fr`) or a scan_substring's mark ([`scs_mark`]) on
/// top, at any view of the window: the backtrack routine's pop, then
/// `btnapl::lemma_napl_resume` or [`lemma_scs_mark_resume`], each
/// keeping x1, so the run over the window too ([`lemma_way_window`]).
pub(crate) proof fn lemma_scs_back_mark(
    is: Seq<Insn>,
    wm: super::btsim::BMem,
    c0: super::btsim::Bm,
    i0: nat,
    p: Program<u8>,
    l: BtLay,
    c: super::btsim::Bm,
    v: crate::vm::spec::AttemptView<u8>,
    st: Seq<crate::vm::spec::ChoiceC>,
    f: nat,
) -> (w: super::btnative::Way)
    requires
        super::btsim::bt_code(is, p, l),
        runs_ok(is, wm, c0),
        super::btsim::exec_b(is, c0, wm, i0) == Some(c),
        super::btnative::at_back(c, super::btnative::vmem(wm, v), p, l, v, st, f),
        v.whole == wm.subj,
        st.len() >= 1,
        l.scs,
        st.last() is Mark,
        !rs_fr(l, st.last()),
        super::btnapl::closed_fr(l, st.last()) || scs_mark(p, l, crate::vm::spec::snap(st.last()).pc)
            // #2108 item 2: or a positive group lookaround's mark.
            || g_start(p, crate::vm::spec::snap(st.last()).pc),
    ensures
        super::btnative::way_ok(
            is,
            super::btnative::vmem(wm, v),
            p,
            l,
            v,
            c,
            w,
            super::btnative::back_t(p, l, v, super::btnative::vmem(wm, v), st, f),
        ),
        super::btsim::exec_b(is, c, wm, w.j) == Some(w.e),
        l.bail ==> super::btnative::way_reads(p, v, w, super::btutf::reads_back(p, v, st, f)),
{
    let vm = super::btnative::vmem(wm, v);
    assert(l.scs ==> scs_adm(p, l));
    reveal(scs_adm);
    let fw = super::btnative::fw_l(l);
    let b = st.len() * fw;
    super::btnative::lemma_fw(l, st.len() as int);
    assert(8 * c.fr.len() >= 8 * b);
    assert forall|s: int| 0 <= s < super::btsim::nsites(l) implies super::btrun::place(#[trigger] l.res[s]) by {
        assert(0 <= l.sitek[s] < p.insts@.len());
    }
    let (j, d) = super::btrun::lemma_back(is, c, vm, l, b);
    if d.m.pc == bail_pc() {
        lemma_x1_kept_le(is, c, vm, j, v.s.len() as int);
        lemma_way_window(is, wm, c0, i0, c, v, j, d);
        return super::btnative::Way { j, e: d, nx: super::btnative::Nx::Bail };
    }
    let t = b - fw;
    assert(t == (st.len() - 1) * fw);
    super::btnative::lemma_stack_pop(c.fr, p, l, st);
    let s = c.fr[t];
    vstd::arithmetic::div_mod::lemma_small_mod(s as nat, 0x1_0000_0000nat);
    let k = l.sitek[s];
    assert(0 <= k < p.insts@.len() && l.site[k] == s && at_code(is, l.res[s], super::btsim::resume_insns(p, l, k)));
    super::btnative::lemma_core_pop(c, d, vm, p, l, v, st);
    let top = st.last();
    let rest = st.drop_last();
    if let ChoiceC::Mark(y, kind) = top {
        assert(super::btnative::frame_enc(c.fr, t, p, l, top));
        assert(rest.push(top) =~= st);
        let w1 = if super::btnapl::closed_fr(l, top) {
            super::btnapl::lemma_napl_resume(is, vm, p, l, v, d, rest, top, c.fr, t, f)
        } else if scs_mark(p, l, y.pc) {
            assert(y.pc == k);
            lemma_scs_mark_resume(is, vm, p, l, v, d, rest, y, kind, f)
        } else {
            // A positive group lookaround's mark (#2108 item 2): BT-group's
            // resume, which keeps x1.
            assert(y.pc == k);
            assert(g_start(p, k));
            reveal(super::btsim::inst_ok);
            assert(super::btsim::inst_ok(p, l, k));
            assert(forall|jv: int| 0 <= jv < nv(l) ==> #[trigger] d.blk[V0 + jv] == super::btnative::var_word(l, y, jv));
            super::btnative::lemma_words_enc(d.blk, l, y);
            super::btgroup::lemma_mark_resume(is, vm, p, l, v, d, rest, y, kind, f)
        };
        let tb = super::btnative::back_t(p, l, v, vm, st, f);
        let w = super::btnative::lemma_way_after(is, vm, p, l, v, c, d, j, w1, tb);
        // BT-scs-u part b: a closed frame lands below it with one less,
        // whose reads give those of backtracking onto it.
        if l.bail && super::btnapl::closed_fr(l, top) && !(w.nx is Bail || w.nx is B3) {
            crate::vm::spec_scs::lemma_scs_prog(p);
            super::btutf_scs::lemma_back_markers(p, v, st, f);
        }
        lemma_x1_then(is, c, d, vm, j, w1.j);
        super::btrun::lemma_then(is, c, d, w1.e, vm, j, w1.j);
        lemma_x1_kept_le(is, c, vm, w.j, v.s.len() as int);
        lemma_way_window(is, wm, c0, i0, c, v, w.j, w.e);
        w
    } else {
        assert(false);
        super::btnative::Way { j, e: d, nx: super::btnative::Nx::Bail }
    }
}

/// `btnative::scs_sim`'s back clause with a cutting verb's choice point
/// on top ([`cut_verb`], #2122), at any view of the window: the backtrack
/// routine's pop, then `btverb::lemma_verb_resume`, which with no
/// boundary (the verb is `spec::rv_free`'s, `spec::lemma_rv_scope`) ends
/// the attempt with the verb's outcome, x1 kept, so the run over the
/// window too ([`lemma_way_window`]).
pub(crate) proof fn lemma_scs_back_verb(
    is: Seq<Insn>,
    wm: super::btsim::BMem,
    c0: super::btsim::Bm,
    i0: nat,
    p: Program<u8>,
    l: BtLay,
    c: super::btsim::Bm,
    v: crate::vm::spec::AttemptView<u8>,
    st: Seq<crate::vm::spec::ChoiceC>,
    f: nat,
) -> (w: super::btnative::Way)
    requires
        super::btsim::bt_code(is, p, l),
        runs_ok(is, wm, c0),
        super::btsim::exec_b(is, c0, wm, i0) == Some(c),
        super::btnative::at_back(c, super::btnative::vmem(wm, v), p, l, v, st, f),
        v.whole == wm.subj,
        st.len() >= 1,
        l.scs,
        st.last() matches ChoiceC::Verb(y) && 0 <= y.pc < p.insts@.len() && cut_verb(p.insts@[y.pc]),
    ensures
        super::btnative::way_ok(
            is,
            super::btnative::vmem(wm, v),
            p,
            l,
            v,
            c,
            w,
            super::btnative::back_t(p, l, v, super::btnative::vmem(wm, v), st, f),
        ),
        super::btsim::exec_b(is, c, wm, w.j) == Some(w.e),
        l.bail ==> super::btnative::way_reads(p, v, w, super::btutf::reads_back(p, v, st, f)),
{
    let vm = super::btnative::vmem(wm, v);
    assert(l.scs ==> scs_adm(p, l));
    reveal(scs_adm);
    crate::vm::spec_scs::lemma_scs_prog(p);
    let fw = super::btnative::fw_l(l);
    let b = st.len() * fw;
    super::btnative::lemma_fw(l, st.len() as int);
    assert(8 * c.fr.len() >= 8 * b);
    assert forall|s: int| 0 <= s < super::btsim::nsites(l) implies super::btrun::place(#[trigger] l.res[s]) by {
        assert(0 <= l.sitek[s] < p.insts@.len());
    }
    let (j, d) = super::btrun::lemma_back(is, c, vm, l, b);
    if d.m.pc == bail_pc() {
        lemma_x1_kept_le(is, c, vm, j, v.s.len() as int);
        lemma_way_window(is, wm, c0, i0, c, v, j, d);
        return super::btnative::Way { j, e: d, nx: super::btnative::Nx::Bail };
    }
    let t = b - fw;
    assert(t == (st.len() - 1) * fw);
    super::btnative::lemma_stack_pop(c.fr, p, l, st);
    let s = c.fr[t];
    vstd::arithmetic::div_mod::lemma_small_mod(s as nat, 0x1_0000_0000nat);
    let k = l.sitek[s];
    assert(0 <= k < p.insts@.len() && l.site[k] == s && at_code(is, l.res[s], super::btsim::resume_insns(p, l, k)));
    super::btnative::lemma_core_pop(c, d, vm, p, l, v, st);
    let top = st.last();
    let rest = st.drop_last();
    if let ChoiceC::Verb(y) = top {
        assert(super::btnative::frame_enc(c.fr, t, p, l, top));
        assert(y.pc == k);
        reveal(super::btsim::inst_ok);
        assert(super::btsim::inst_ok(p, l, k));
        assert(forall|jv: int| 0 <= jv < nv(l) ==> #[trigger] d.blk[V0 + jv] == super::btnative::var_word(l, y, jv));
        super::btnative::lemma_words_enc(d.blk, l, y);
        assert(rest.push(top) =~= st);
        // No boundary: the verb is `rv_free`'s, unnamed.
        assert(crate::vm::spec::verb_kind(p, k) is Some);
        assert(crate::vm::spec::rv_verb(p, k));
        crate::vm::spec::lemma_rv_scope(p, k);
        super::btscope::lemma_vscope_m(p, l.ctx, k);
        assert(super::btscope::vscope_m(p, l.ctx, k) < 0);
        let w1 = super::btverb::lemma_verb_resume(is, vm, p, l, v, d, rest, y, f);
        // BT-scs-u part b: with the bail class, the reads of where it lands
        // give those of backtracking onto it, as `btnative::lemma_back_step`'s.
        if l.bail && !(w1.nx is Bail) && super::btnative::nx_reads(p, v, w1.nx) {
            reveal(super::btsim::bail_nv);
            assert(super::btsim::verb_ok(p, l, k));
            assert(!crate::vm::spec::no_verb(p));
            assert(super::btsim::bt_code_u(is, p, l));
            super::btutf::lemma_reads_vback(p, l.ctx, v, rest, y, f);
        }
        let tb = super::btnative::back_t(p, l, v, vm, st, f);
        let w = super::btnative::lemma_way_after(is, vm, p, l, v, c, d, j, w1, tb);
        lemma_x1_then(is, c, d, vm, j, w1.j);
        super::btrun::lemma_then(is, c, d, w1.e, vm, j, w1.j);
        lemma_x1_kept_le(is, c, vm, w.j, v.s.len() as int);
        lemma_way_window(is, wm, c0, i0, c, v, w.j, w.e);
        w
    } else {
        assert(false);
        super::btnative::Way { j, e: d, nx: super::btnative::Nx::Bail }
    }
}

/// BT-scs's admission, `btsim::bt_code_u`'s clause under the flag: a
/// `spec_scs::scs_prog` program, every instruction one a
/// scan_substring's program may hold ([`scs_inst`]), btnapl's flag (so
/// that [`own_s`] holds at each scan_substring), and the backtrack
/// routine laid out after the last template (`btvalidate`'s layout puts
/// it there). With the bail class every positive group start, a
/// lookbehind's too, keeps x1 ([`x1_grp`]; BT-scs-lbg, #2396, retired
/// BT-scs-u part b's "only lookaheads'"). Opaque, as `btsim::lay_nc` is,
/// so that the templates' proofs, which unfold the code, do not carry
/// its quantifier.
#[verifier::opaque]
pub(crate) open spec fn scs_adm(p: Program<u8>, l: BtLay) -> bool {
    let n = p.insts@.len() as int;
    &&& crate::vm::spec_scs::scs_prog(p)
    &&& forall|k: int| 0 <= k < n ==> #[trigger] scs_inst(p, k)
    &&& l.napl
    &&& l.back ==l.heads[n - 1] + super::btsim::tmpl(p, l, n - 1).len()
    // The entry's stub goes to the first template (`btsim::stub_to`): no
    // next start's skip.
    &&& l.skip.len() == 0
}

/// A layout with the flag has verbs (BT-scs-u route, #2380): a layout
/// without them is a `btsim::lay_nc` program's, which has no non-atomic
/// lookaround, and a scan_substring is one ([`lemma_scs_na`]).
pub(crate) proof fn lemma_scs_verbs(p: Program<u8>, l: BtLay)
    requires
        l.scs,
        l.scs ==> scs_adm(p, l),
        !l.verbs ==> super::btsim::lay_nc(p),
    ensures
        l.verbs,
{
    reveal(scs_adm);
    lemma_scs_na(p);
    reveal(super::btsim::lay_nc);
}

/// A layout with the flag of a program whose lookbehinds read alike in
/// both modes (`spec_napl::napl_u`, which `btsim::bt_code_u` asks under
/// btnapl's flag) is of a `spec_scs::scs_prog` program outside UTF mode
/// too (BT-scs-u route, #2380).
pub(crate) proof fn lemma_scs_u_prog(p: Program<u8>, l: BtLay)
    requires
        l.scs,
        scs_adm(p, l),
        crate::vm::spec_napl::napl_u(p),
    ensures
        crate::vm::spec_scs::scs_prog(super::btsim::nonutf(p)),
        crate::vm::spec_napl::napl_u(super::btsim::nonutf(p)),
        crate::vm::spec_scs::scs_u(super::btsim::nonutf(p)),
{
    reveal(scs_adm);
    let q = super::btsim::nonutf(p);
    assert(q.insts == p.insts);
    crate::vm::spec_scs::lemma_scs_u_nonutf(p, q);
}

/// [`scs_adm`] reads no mode, where the lookbehinds read alike in both
/// modes (`spec_napl::napl_u`) and the last template is the same in both
/// (BT-scs-u route, #2380).
pub(crate) proof fn lemma_scs_adm_nonutf(p: Program<u8>, l: BtLay)
    requires
        l.scs,
        scs_adm(p, l),
        crate::vm::spec_napl::napl_u(p),
        super::btsim::tmpl(super::btsim::nonutf(p), l, p.insts@.len() - 1) == super::btsim::tmpl(
            p,
            l,
            p.insts@.len() - 1,
        ),
    ensures
        scs_adm(super::btsim::nonutf(p), l),
{
    reveal(scs_adm);
    let q = super::btsim::nonutf(p);
    let n = p.insts@.len() as int;
    assert(q.insts == p.insts && q.literals == p.literals);
    lemma_scs_u_prog(p, l);
    assert forall|k: int| 0 <= k < n implies #[trigger] scs_inst(q, k) == scs_inst(p, k) && g_start(q, k) == g_start(
        p,
        k,
    ) by {
        crate::vm::spec_napl::lemma_napl_u_same(p, q, k);
        super::btlookn::lemma_wide_same(p, q, k);
    }
    assert forall|k: int| 0 <= k < n implies #[trigger] scs_inst(q, k) by {
        assert(scs_inst(p, k));
    }
}

/// A layout with a next start's skip has no flag ([`scs_adm`]).
pub(crate) proof fn lemma_skip_noscs(p: Program<u8>, l: BtLay)
    requires
        l.skip.len() > 0,
        l.scs ==> scs_adm(p, l),
    ensures
        !l.scs,
{
    reveal(scs_adm);
}

/// A layout with the flag has no next start's skip ([`scs_adm`]).
pub(crate) proof fn lemma_scs_noskip(p: Program<u8>, l: BtLay)
    requires
        l.scs,
        l.scs ==> scs_adm(p, l),
    ensures
        l.skip.len() == 0,
{
    reveal(scs_adm);
}

/// Under [`scs_adm`], every template ends at or before the backtrack
/// routine.
pub(crate) proof fn lemma_back_after(is: Seq<Insn>, p: Program<u8>, l: BtLay, k: int)
    requires
        super::btsim::bt_code(is, p, l),
        scs_adm(p, l),
        0 <= k < p.insts@.len(),
    ensures
        l.heads[k] + super::btsim::tmpl(p, l, k).len() <= l.back,
        l.heads[k] + super::btsim::chg_len(l.chg[k]) <= l.heads[k] + super::btsim::tmpl(p, l, k).len(),
    decreases p.insts@.len() - k,
{
    // #2148: `tmpl` stays opaque here, so that no level of the induction
    // unfolds `btsim::body_insns`; its charge is [`lemma_tmpl_chg`]'s.
    reveal(scs_adm);
    lemma_tmpl_chg(p, l, k);
    if k + 1 < p.insts@.len() {
        lemma_back_after(is, p, l, k + 1);
        assert(l.heads[k + 1] == l.heads[k] + super::btsim::tmpl(p, l, k).len());
    }
}

/// A template is at least its charge (`btsim::tmpl`), with its body
/// (`btsim::body_insns`) left folded (#2148).
proof fn lemma_tmpl_chg(p: Program<u8>, l: BtLay, k: int)
    ensures
        super::btsim::chg_len(l.chg[k]) <= super::btsim::tmpl(p, l, k).len(),
{
    hide(super::btsim::body_insns);
    reveal(super::btsim::tmpl);
    let h = l.heads[k];
    assert(super::btsim::chg_insns(h, l.chg[k]).len() == super::btsim::chg_len(l.chg[k]));
    assert(super::btsim::tmpl(p, l, k) == super::btsim::chg_insns(h, l.chg[k]) + super::btsim::body_insns(
        p,
        l,
        k,
        h + super::btsim::chg_len(l.chg[k]),
    ));
}

/// `btnative::scs_sim`'s head clause at a scan_substring's `LookStart`
/// ([`own_heads`]' first arm), at any view of the window: the head's
/// charge (`btnative::lemma_head_charge`), then [`lemma_sstart_step`],
/// over the view's memory, which is the run over the window too
/// ([`lemma_way_window`], from x1 kept by the charge and only lowered by
/// the start). The call's NOTEOL is the attempt's start's ([`runs_ok`]
/// keeps the call words), which `rel_core` at the whole view has off
/// ([`vs_inv`]).
pub(crate) proof fn lemma_scs_head_start(
    is: Seq<Insn>,
    wm: super::btsim::BMem,
    c0: super::btsim::Bm,
    i0: nat,
    p: Program<u8>,
    l: BtLay,
    c: super::btsim::Bm,
    v: crate::vm::spec::AttemptView<u8>,
    cfg: crate::vm::spec::Config,
    st: Seq<crate::vm::spec::ChoiceC>,
    f: nat,
) -> (w: super::btnative::Way)
    requires
        super::btsim::bt_code(is, p, l),
        l.scs,
        runs_ok(is, wm, c0),
        super::btsim::exec_b(is, c0, wm, i0) == Some(c),
        super::btnative::at_head(c, super::btnative::vmem(wm, v), p, l, v, cfg, st, f),
        v.whole == wm.subj,
        crate::vm::spec_scs::scs_at(p, cfg.pc),
        c0.blk[super::btenc::B_NOTEOL as int] == 0,
    ensures
        super::btnative::way_ok(
            is,
            super::btnative::vmem(wm, v),
            p,
            l,
            v,
            c,
            w,
            super::btnative::run_t(p, l, v, super::btnative::vmem(wm, v), cfg, st, f),
        ),
        super::btsim::exec_b(is, c, wm, w.j) == Some(w.e),
        l.bail ==> super::btnative::way_reads(p, v, w, super::btutf::reads_ascii(p, v, cfg, st, f)),
{
    let vm = super::btnative::vmem(wm, v);
    let k = cfg.pc;
    assert(l.scs ==> scs_adm(p, l));
    reveal(scs_adm);
    crate::vm::spec_scs::lemma_scs_apart(p, k);
    crate::vm::spec_scs::lemma_scs_prog(p);
    assert(own_s(p, l, k));
    super::btnative::lemma_heads_ge(is, p, l, k);
    super::btnative::lemma_charges(p, l, k);
    super::btnative::lemma_body_code(is, p, l, k);
    let (j0, c1) = super::btnative::lemma_head_charge(is, vm, p, l, v, c, cfg, st, f);
    lemma_x1_kept_le(is, c, vm, j0, v.s.len() as int);
    if c1.m.pc == bail_pc() {
        assert(l.chg[k] > 0);
        lemma_way_window(is, wm, c0, i0, c, v, j0, c1);
        return super::btnative::Way { j: j0, e: c1, nx: super::btnative::Nx::Bail };
    }
    // The template past the charge: the start's.
    let q = l.heads[k] + super::btsim::chg_len(l.chg[k]);
    assert(c1.m.pc == q);
    assert(super::btsim::inst_ok(p, l, k));
    reveal(super::btsim::inst_ok);
    assert(super::btnapl::start_ok(p, l, k));
    assert(sstart_ok(p, l, k));
    let gs = scs_groups(p, k);
    assert(super::btsim::body_insns(p, l, k, q) == sstart_insns(p, l, k, q));
    lemma_sstart_len(p, l, k, q);
    // The next head charges, and the backtrack routine is after it.
    super::btnapl::lemma_next_chg(p, l, k);
    lemma_back_after(is, p, l, k);
    lemma_back_after(is, p, l, k + 1);
    super::btnative::lemma_heads_ge(is, p, l, k + 1);
    assert(l.heads[k + 1] == l.heads[k] + super::btsim::tmpl(p, l, k).len());
    // The site.
    assert(l.site[k] == -1 || (0 <= l.site[k] < super::btsim::nsites(l) && l.sitek[l.site[k]] == k));
    // The list and its groups' slots.
    assert(0 <= crate::vm::spec_scs::scs_list(p, k) < p.lists@.len());
    assert forall|j: int| 0 <= j < gs.len() implies 2 * (#[trigger] gs[j]) + 1 < cfg.slots.len() by {
        assert(gs[j] <= p.captures);
    }
    // The call's NOTEOL: the start's, which every state of its run keeps.
    super::btrun::lemma_exec_b_split(is, c0, wm, i0, j0);
    lemma_way_window(is, wm, c0, i0, c, v, j0, c1);
    assert(super::btsim::exec_b(is, c0, wm, i0 + j0) == Some(c1));
    assert(run_ok_at(is, c1, c0, wm));
    assert(c1.blk[super::btenc::B_NOTEOL as int] == 0);
    assert(super::btnative::rel_core(c1, vm, p, l, v, st));
    super::btsim::lemma_code_no_mark(is, p, l);
    let w1 = lemma_sstart_step(is, vm, p, l, v, c1, cfg, st, f, q);
    let t = super::btnative::run_t(p, l, v, vm, cfg, st, f);
    let w = super::btnative::lemma_way_after(is, vm, p, l, v, c, c1, j0, w1, t);
    // BT-scs-u part b: the reads where it lands ([`scs_nx`]) give those
    // at the start.
    if l.bail && !(w.nx is Bail || w.nx is B3) && super::btnative::nx_reads(p, v, w.nx) {
        lemma_scs_nx_reads(p, v, cfg, st, f);
    }
    lemma_x1_le_then(is, c, c1, vm, j0, w1.j, v.s.len() as int);
    lemma_way_window(is, wm, c0, i0, c, v, w.j, w.e);
    w
}

/// Every state the run from `c0` over the window reaches has x12 the
/// whole length: what the x12 stub gives the run (`btcheck::x12_ok`,
/// [`lemma_bt_x12`], [`lemma_x12_runs_entry`]), and the send's guard
/// reads (`cmp x11, x12`, [`lemma_send_step`]) and the next start's
/// ([`scs_guard`]).
pub(crate) open spec fn x12_runs(is: Seq<Insn>, wm: super::btsim::BMem, c0: super::btsim::Bm) -> bool {
    forall|j: nat| #[trigger] super::btsim::exec_b(is, c0, wm, j) is Some ==> super::btsim::exec_b(is, c0, wm, j)->0.m.x[12]
        == wm.subj.len()
}

/// `btnative::scs_sim`'s head clause at a scan_substring's `LookEnd`
/// ([`own_heads`]' second arm), at any view of the window: the head's
/// charge (`btnative::lemma_head_charge`), the run over the window too
/// ([`lemma_way_window`], x1 kept), then [`lemma_send_step`], which puts
/// back a longer end in x1 but loads nothing from the subject
/// ([`ld_free`]), so that its run over the view's memory is the run over
/// the window (`btrun::lemma_way_loads`). The call's NOTEOL is the
/// attempt's start's, as [`lemma_scs_head_start`]'s; x12 is the whole
/// length at every state the run reaches ([`x12_runs`]).
pub(crate) proof fn lemma_scs_head_end(
    is: Seq<Insn>,
    wm: super::btsim::BMem,
    c0: super::btsim::Bm,
    i0: nat,
    p: Program<u8>,
    l: BtLay,
    c: super::btsim::Bm,
    v: crate::vm::spec::AttemptView<u8>,
    cfg: crate::vm::spec::Config,
    st: Seq<crate::vm::spec::ChoiceC>,
    f: nat,
) -> (w: super::btnative::Way)
    requires
        super::btsim::bt_code(is, p, l),
        l.scs,
        runs_ok(is, wm, c0),
        x12_runs(is, wm, c0),
        super::btsim::exec_b(is, c0, wm, i0) == Some(c),
        super::btnative::at_head(c, super::btnative::vmem(wm, v), p, l, v, cfg, st, f),
        v.whole == wm.subj,
        p.insts@[cfg.pc] is LookEnd,
        // No one-step lookahead's (#2047: `lemma_scs_head_ord`'s).
        !(cfg.pc >= 2 && crate::vm::spec::look1_at(p, cfg.pc - 2)),
        // A scan_substring's (#2108 item 2: a group lookaround's is
        // `lemma_scs_head_gend`'s).
        own_s(p, l, cfg.pc),
        c0.blk[super::btenc::B_NOTEOL as int] == 0,
        // TODO(#2047): from the entry premises, with NOTEOL's.
        wm.subj.len() < 0x8000_0000_0000_0000,
        wm.subj.len() < usize::MAX,
    ensures
        super::btnative::way_ok(
            is,
            super::btnative::vmem(wm, v),
            p,
            l,
            v,
            c,
            w,
            super::btnative::run_t(p, l, v, super::btnative::vmem(wm, v), cfg, st, f),
        ),
        super::btsim::exec_b(is, c, wm, w.j) == Some(w.e),
        l.bail ==> super::btnative::way_reads(p, v, w, super::btutf::reads_ascii(p, v, cfg, st, f)),
{
    let vm = super::btnative::vmem(wm, v);
    let k = cfg.pc;
    assert(l.scs ==> scs_adm(p, l));
    reveal(scs_adm);
    crate::vm::spec_scs::lemma_scs_prog(p);
    assert(own_s(p, l, k));
    super::btnative::lemma_heads_ge(is, p, l, k);
    super::btnative::lemma_charges(p, l, k);
    super::btnative::lemma_body_code(is, p, l, k);
    let (j0, c1) = super::btnative::lemma_head_charge(is, vm, p, l, v, c, cfg, st, f);
    lemma_x1_kept_le(is, c, vm, j0, v.s.len() as int);
    lemma_way_window(is, wm, c0, i0, c, v, j0, c1);
    if c1.m.pc == bail_pc() {
        assert(l.chg[k] > 0);
        return super::btnative::Way { j: j0, e: c1, nx: super::btnative::Nx::Bail };
    }
    // The template past the charge: the end's.
    let q = l.heads[k] + super::btsim::chg_len(l.chg[k]);
    assert(c1.m.pc == q);
    assert(super::btsim::inst_ok(p, l, k));
    reveal(super::btsim::inst_ok);
    assert(super::btnapl::own_n(p, l, k));
    assert(super::btnapl::end_ok(p, l, k));
    assert(send_ok(p, l, k));
    let ms = l.site[l.dw[k]];
    let next = l.heads[k + 1];
    assert(super::btsim::body_insns(p, l, k, q) == send_insns(q, l, ms, next));
    lemma_send_len(q, l, ms, next);
    // The next head charges, and the backtrack routine is after it.
    super::btnapl::lemma_next_chg(p, l, k);
    super::btnative::lemma_heads_ge(is, p, l, k + 1);
    assert(l.heads[k + 1] == l.heads[k] + super::btsim::tmpl(p, l, k).len());
    // The start's site.
    let j = l.dw[k];
    assert(l.site[j] == -1 || (0 <= l.site[j] < super::btsim::nsites(l) && l.sitek[l.site[j]] == j));
    // The scans' facts.
    assert(!super::btvlb::own_v(p, l, k));
    super::btnapl::lemma_core_sframes(is, c1, vm, p, l, v, st, k);
    // The call's NOTEOL and x12: the start's, and every reached state's.
    super::btrun::lemma_exec_b_split(is, c0, wm, i0, j0);
    assert(super::btsim::exec_b(is, c0, wm, i0 + j0) == Some(c1));
    assert(run_ok_at(is, c1, c0, wm));
    assert(c1.blk[super::btenc::B_NOTEOL as int] == 0);
    assert(c1.m.x[12] == v.whole.len());
    assert(super::btnative::rel_core(c1, vm, p, l, v, st));
    super::btsim::lemma_code_no_mark(is, p, l);
    let w1 = lemma_send_step(is, vm, p, l, v, c1, cfg, st, f, q);
    let t = super::btnative::run_t(p, l, v, vm, cfg, st, f);
    let w = super::btnative::lemma_way_after(is, vm, p, l, v, c, c1, j0, w1, t);
    // BT-scs-u part b: the reads where it lands ([`scs_nx`]) give those
    // at the end.
    if l.bail && !(w.nx is Bail || w.nx is B3) && super::btnative::nx_reads(p, v, w.nx) {
        lemma_scs_nx_reads(p, v, cfg, st, f);
    }
    // The send's run over the window: it loads nothing.
    reveal(super::btnative::prefix_of);
    assert(super::btrun::view_mem(wm, vm));
    lemma_ld_loads(is, c1, vm, w1.j);
    super::btrun::lemma_way_loads(is, c1, wm, vm, w1.j, w1.e);
    super::btrun::lemma_then(is, c, c1, w1.e, wm, j0, w1.j);
    super::btrun::lemma_then(is, c, c1, w1.e, vm, j0, w1.j);
    w
}

/// `btnative::scs_sim`'s head clause at a positive group lookaround's
/// `LookEnd` (#2108 item 2; [`own_heads`]' last arm), at any view of the
/// window: the head's charge (`btnative::lemma_head_charge`), the run
/// over the window too ([`lemma_way_window`], x1 kept), then
/// `btnaplg::lemma_gend_step`, which loads nothing from the subject
/// ([`ld_free`]), so that its run over the view's memory is the run over
/// the window (`btrun::lemma_way_loads`), as [`lemma_scs_head_end`]'s.
/// Its data word names no scan_substring ([`own_s`]), no non-atomic
/// lookaround (`spec_scs::scs_prog` has none) and no variable-length
/// lookbehind ([`scs_inst`]), so `btnapl::end_ok_n` names a positive
/// group lookaround's (`btnaplg::gend_at`).
pub(crate) proof fn lemma_scs_head_gend(
    is: Seq<Insn>,
    wm: super::btsim::BMem,
    c0: super::btsim::Bm,
    i0: nat,
    p: Program<u8>,
    l: BtLay,
    c: super::btsim::Bm,
    v: crate::vm::spec::AttemptView<u8>,
    cfg: crate::vm::spec::Config,
    st: Seq<crate::vm::spec::ChoiceC>,
    f: nat,
) -> (w: super::btnative::Way)
    requires
        super::btsim::bt_code(is, p, l),
        l.scs,
        runs_ok(is, wm, c0),
        super::btsim::exec_b(is, c0, wm, i0) == Some(c),
        super::btnative::at_head(c, super::btnative::vmem(wm, v), p, l, v, cfg, st, f),
        v.whole == wm.subj,
        p.insts@[cfg.pc] is LookEnd,
        !(cfg.pc >= 2 && crate::vm::spec::look1_at(p, cfg.pc - 2)),
        !own_s(p, l, cfg.pc),
    ensures
        super::btnative::way_ok(
            is,
            super::btnative::vmem(wm, v),
            p,
            l,
            v,
            c,
            w,
            super::btnative::run_t(p, l, v, super::btnative::vmem(wm, v), cfg, st, f),
        ),
        super::btsim::exec_b(is, c, wm, w.j) == Some(w.e),
        l.bail ==> super::btnative::way_reads(p, v, w, super::btutf::reads_ascii(p, v, cfg, st, f)),
{
    let vm = super::btnative::vmem(wm, v);
    let k = cfg.pc;
    assert(l.scs ==> scs_adm(p, l));
    reveal(scs_adm);
    crate::vm::spec_scs::lemma_scs_prog(p);
    super::btnative::lemma_heads_ge(is, p, l, k);
    super::btnative::lemma_charges(p, l, k);
    super::btnative::lemma_body_code(is, p, l, k);
    let (j0, c1) = super::btnative::lemma_head_charge(is, vm, p, l, v, c, cfg, st, f);
    lemma_x1_kept_le(is, c, vm, j0, v.s.len() as int);
    lemma_way_window(is, wm, c0, i0, c, v, j0, c1);
    if c1.m.pc == bail_pc() {
        assert(l.chg[k] > 0);
        return super::btnative::Way { j: j0, e: c1, nx: super::btnative::Nx::Bail };
    }
    // The end's template: `btnaplg`'s.
    assert(super::btsim::inst_ok(p, l, k));
    reveal(super::btsim::inst_ok);
    assert(super::btnapl::own_n(p, l, k));
    assert(super::btnapl::end_ok(p, l, k));
    assert(!super::btvlb::own_v(p, l, k)) by {
        let d = l.dw[k];
        if 0 <= d < k {
            assert(scs_inst(p, d));
        }
    }
    assert(super::btnapl::end_ok_n(p, l, k));
    let j = l.dw[k];
    assert(0 <= j < k);
    assert(!crate::vm::spec_napl::look_n_at(p, j));
    assert(super::btnaplg::gend_at(p, l, k));
    let w1 = super::btnaplg::lemma_gend_step(is, vm, p, l, v, c1, cfg, st, f);
    let t = super::btnative::run_t(p, l, v, vm, cfg, st, f);
    let w = super::btnative::lemma_way_after(is, vm, p, l, v, c, c1, j0, w1, t);
    // BT-scs-u part b: the reads where it lands give those at the end.
    if l.bail && !(w.nx is Bail || w.nx is B3) && super::btnative::nx_reads(p, v, w.nx) {
        if let crate::vm::spec::GroupNext::Go(n, s) = crate::vm::spec_napl::napl_step(p, v, cfg, st) {
            super::btutf_scs::lemma_gend_reads(p, v, cfg, st, f, n, s);
        }
    }
    // The end's run over the window: it loads nothing.
    reveal(super::btnative::prefix_of);
    assert(super::btrun::view_mem(wm, vm));
    lemma_ld_loads(is, c1, vm, w1.j);
    super::btrun::lemma_way_loads(is, c1, wm, vm, w1.j, w1.e);
    super::btrun::lemma_then(is, c, c1, w1.e, wm, j0, w1.j);
    super::btrun::lemma_then(is, c, c1, w1.e, vm, j0, w1.j);
    w
}

/// `btnative::scs_sim`'s head clause at this module's templates (a
/// lookaround's start or end), over the states the run from `c0` reaches:
/// what is left to show of the heads once the ordinary templates' are
/// [`lemma_scs_head_ord`]'s and [`lemma_scs_head_rep`]'s.
pub(crate) open spec fn own_heads(is: Seq<Insn>, wm: super::btsim::BMem, c0: super::btsim::Bm, p: Program<u8>, l: BtLay) -> bool {
    forall|
        i: nat,
        c: super::btsim::Bm,
        v: crate::vm::spec::AttemptView<u8>,
        cfg: crate::vm::spec::Config,
        st: Seq<ChoiceC>,
        f: nat,
    |
        #![trigger super::btsim::exec_b(is, c0, wm, i), super::btnative::at_head(c, super::btnative::vmem(wm, v), p, l, v, cfg, st, f)]
        super::btsim::exec_b(is, c0, wm, i) == Some(c) && super::btnative::at_head(
            c,
            super::btnative::vmem(wm, v),
            p,
            l,
            v,
            cfg,
            st,
            f,
        ) && v.whole == wm.subj && (p.insts@[cfg.pc] is LookStart || p.insts@[cfg.pc] is LookEnd) ==> exists|
            w: super::btnative::Way,
        |
            #[trigger] super::btnative::way_ok(
                is,
                super::btnative::vmem(wm, v),
                p,
                l,
                v,
                c,
                w,
                super::btnative::run_t(p, l, v, super::btnative::vmem(wm, v), cfg, st, f),
            ) && super::btsim::exec_b(is, c, wm, w.j) == Some(w.e) && (l.bail ==> super::btnative::way_reads(
                p,
                v,
                w,
                super::btutf::reads_ascii(p, v, cfg, st, f),
            ))
}

/// [`own_heads`] from its two arms: a `LookStart` in an admitted program
/// is a scan_substring's ([`scs_inst`]; [`lemma_scs_head_start`]), and a
/// `LookEnd` is [`lemma_scs_head_end`]'s.
pub(crate) proof fn lemma_own_heads(is: Seq<Insn>, wm: super::btsim::BMem, c0: super::btsim::Bm, p: Program<u8>, l: BtLay)
    requires
        super::btsim::bt_code(is, p, l),
        l.scs,
        runs_ok(is, wm, c0),
        x12_runs(is, wm, c0),
        c0.blk[super::btenc::B_NOTEOL as int] == 0,
        wm.subj.len() < 0x8000_0000_0000_0000,
        wm.subj.len() < usize::MAX,
    ensures
        own_heads(is, wm, c0, p, l),
{
    assert(l.scs ==> scs_adm(p, l));
    reveal(scs_adm);
    assert forall|
        i: nat,
        c: super::btsim::Bm,
        v: crate::vm::spec::AttemptView<u8>,
        cfg: crate::vm::spec::Config,
        st: Seq<ChoiceC>,
        f: nat,
    |
        #![trigger super::btsim::exec_b(is, c0, wm, i), super::btnative::at_head(c, super::btnative::vmem(wm, v), p, l, v, cfg, st, f)]
        super::btsim::exec_b(is, c0, wm, i) == Some(c) && super::btnative::at_head(
            c,
            super::btnative::vmem(wm, v),
            p,
            l,
            v,
            cfg,
            st,
            f,
        ) && v.whole == wm.subj && (p.insts@[cfg.pc] is LookStart || p.insts@[cfg.pc] is LookEnd) implies exists|
            w: super::btnative::Way,
        |
            #[trigger] super::btnative::way_ok(
                is,
                super::btnative::vmem(wm, v),
                p,
                l,
                v,
                c,
                w,
                super::btnative::run_t(p, l, v, super::btnative::vmem(wm, v), cfg, st, f),
            ) && super::btsim::exec_b(is, c, wm, w.j) == Some(w.e) && (l.bail ==> super::btnative::way_reads(
                p,
                v,
                w,
                super::btutf::reads_ascii(p, v, cfg, st, f),
            )) by {
        assert(0 <= cfg.pc < p.insts@.len());
        assert(scs_inst(p, cfg.pc));
        if super::btsim::look1_part(p, cfg.pc) {
            // A one-step lookahead's start or its `LookEnd` (#2047): an
            // ordinary template that keeps x1.
            assert(x1_look(p, cfg.pc));
            let w = lemma_scs_head_ord(is, wm, c0, i, p, l, c, v, cfg, st, f);
        } else if g_start(p, cfg.pc) {
            // A positive group lookaround's start (#2108 item 2):
            // BT-group's template, which keeps x1.
            assert(x1_grp(p, l, cfg.pc));
            let w = lemma_scs_head_ord(is, wm, c0, i, p, l, c, v, cfg, st, f);
        } else if p.insts@[cfg.pc] is LookStart {
            assert(crate::vm::spec_scs::scs_at(p, cfg.pc));
            let w = lemma_scs_head_start(is, wm, c0, i, p, l, c, v, cfg, st, f);
        } else if own_s(p, l, cfg.pc) {
            let w = lemma_scs_head_end(is, wm, c0, i, p, l, c, v, cfg, st, f);
        } else {
            // A positive group lookaround's end (#2108 item 2).
            let w = lemma_scs_head_gend(is, wm, c0, i, p, l, c, v, cfg, st, f);
        }
    }
}

/// Under the flag's admission ([`scs_adm`]) a frame the relation holds is
/// a choice point's, a repeat's but a `\R` one's ([`ord_top`]'s), or a
/// restore marker, a closed frame or a scan_substring's mark: no other
/// instruction an admitted program holds ([`scs_inst`]) has a site.
pub(crate) proof fn lemma_scs_tops(is: Seq<Insn>, p: Program<u8>, l: BtLay, fr: Seq<int>, b: int, ch: ChoiceC)
    requires
        super::btsim::bt_code(is, p, l),
        l.scs,
        super::btnative::frame_enc(fr, b, p, l, ch),
    ensures
        ch is At || (ch matches ChoiceC::Rep(y, _) && y.pc >= 0 && !(p.insts@[y.pc + 1] is AnyNewline) && !(
        p.insts@[y.pc + 1] is NlWide) && !(p.insts@[y.pc + 1] is ExtGrapheme) && !(p.insts@[y.pc + 1] is Literal)) || (ch is Mark
            && (rs_fr(l, ch) || super::btnapl::closed_fr(l, ch) || scs_mark(p, l, crate::vm::spec::snap(ch).pc)
            // #2108 item 2: or a positive group lookaround's mark.
            || g_start(p, crate::vm::spec::snap(ch).pc)))
            // #2122: or a cutting verb's choice point.
            || (ch matches ChoiceC::Verb(y) && 0 <= y.pc < p.insts@.len() && cut_verb(p.insts@[y.pc])),
{
    assert(l.scs ==> scs_adm(p, l));
    reveal(scs_adm);
    crate::vm::spec_scs::lemma_scs_prog(p);
    reveal(scs_mark);
    let n = p.insts@.len() as int;
    let s = fr[b];
    let k = l.sitek[s];
    assert(0 <= k < n);
    assert(scs_inst(p, k));
    match ch {
        ChoiceC::Rep(y, aux) => {
            if y.pc < 0 {
                assert(super::btvlb::retry_enc(fr, b, p, l, y, aux));
                assert(super::btvlb::own_v(p, l, k));
                let j = l.dw[k];
                assert(0 <= j < k);
                assert(crate::vm::spec_vlb::look_v_at(super::btsim::nonutf(p), j));
                assert(scs_inst(p, j));
                assert(!crate::vm::spec_scs::scs_at(p, j));
                assert(false);
            }
        },
        ChoiceC::Mark(y, kind) => {
            if !rs_fr(l, ch) && !super::btnapl::closed_fr(l, ch) {
                assert(y.pc == k);
                if g_start(p, k) {
                } else if p.insts@[k] is LookStart {
                    assert(crate::vm::spec_scs::scs_at(p, k));
                    assert(scs_mark(p, l, k));
                } else {
                    assert(!(kind is Atomic));
                    assert(!crate::vm::spec::look_gc_at(p, k));
                    assert(!super::btnapl::napl_at(p, l, k));
                    assert(false);
                }
            }
        },
        ChoiceC::Verb(y) => {
            assert(y.pc == k);
            assert(p.insts@[k] is Verb);
            assert(cut_verb(p.insts@[k]));
        },
        ChoiceC::Rec(y) => {
            assert(y.pc == k);
            assert(false);
        },
        _ => {},
    }
}


/// `btnative::scs_sim`'s back clause with no frame left, at any view of
/// the window: the routine finds no frame (`btrun::lemma_back`) and goes
/// to the next start's guard (`btsim::back_nx`, [`scs_guard`]; main's Q5
/// (a)), which bails unless x1 is x12, the whole length
/// ([`x12_runs`]); past it x1 is the whole length, so the view is the
/// whole subject, and the routine lands at the next start as the VM's
/// "no match" (`btnative::lemma_back_step`'s arm). x1 is kept throughout,
/// so the run over the view is the run over the window
/// ([`lemma_way_window`]).
pub(crate) proof fn lemma_scs_back_empty(
    is: Seq<Insn>,
    wm: super::btsim::BMem,
    c0: super::btsim::Bm,
    i: nat,
    p: Program<u8>,
    l: BtLay,
    c: super::btsim::Bm,
    v: crate::vm::spec::AttemptView<u8>,
    st: Seq<ChoiceC>,
    f: nat,
) -> (w: super::btnative::Way)
    requires
        super::btsim::bt_code(is, p, l),
        l.scs,
        runs_ok(is, wm, c0),
        x12_runs(is, wm, c0),
        super::btsim::exec_b(is, c0, wm, i) == Some(c),
        super::btnative::at_back(c, super::btnative::vmem(wm, v), p, l, v, st, f),
        v.whole == wm.subj,
        st.len() == 0,
    ensures
        super::btnative::way_ok(
            is,
            super::btnative::vmem(wm, v),
            p,
            l,
            v,
            c,
            w,
            super::btnative::back_t(p, l, v, super::btnative::vmem(wm, v), st, f),
        ),
        super::btsim::exec_b(is, c, wm, w.j) == Some(w.e),
        l.bail ==> super::btnative::way_reads(p, v, w, super::btutf::reads_back(p, v, st, f)),
{
    assert(l.scs ==> scs_adm(p, l));
    reveal(scs_adm);
    let vm = super::btnative::vmem(wm, v);
    let fw = super::btnative::fw_l(l);
    super::btnative::lemma_fw(l, 0);
    assert forall|s: int| 0 <= s < super::btsim::nsites(l) implies super::btrun::place(#[trigger] l.res[s]) by {
        assert(0 <= l.sitek[s] < p.insts@.len());
    }
    let (j, d) = super::btrun::lemma_back(is, c, vm, l, 0);
    assert(d.m.pc == super::btsim::back_nx(l));
    // The guard's words, past the stub.
    super::btrun::lemma_next_at(is, l);
    let sp = super::btsim::stub_pc(l);
    let g = sp + x12_stub_len();
    lemma_x12_stub_len(sp, super::btsim::stub_to(l));
    lemma_at_code_split(is, sp, x12_stub_insns(sp, super::btsim::stub_to(l)), scs_guard(g));
    super::btrun::lemma_at(is, g, scs_guard(g), 0);
    super::btrun::lemma_at(is, g, scs_guard(g), 1);
    assert(g == d.m.pc);
    super::btrun::lemma_s_cmpreg(is, d, vm, 12, 1);
    let d1 = super::btsim::exec_b(is, d, vm, 1)->0;
    super::btrun::lemma_s_bc(is, d1, vm, Cond::Ne, bail_pc());
    let e = super::btsim::exec_b(is, d1, vm, 1)->0;
    super::btrun::lemma_then(is, c, d, d1, vm, j, 1);
    super::btrun::lemma_then(is, c, d1, e, vm, j + 1, 1);
    lemma_x1_more(is, c, vm, j, d);
    lemma_x1_more(is, c, vm, j + 1, d1);
    let j2 = j + 2;
    // x12 is the whole length: `d` is reached from `c0` over the window
    // too.
    lemma_x1_kept_le(is, c, vm, j2, v.s.len() as int);
    lemma_way_window(is, wm, c0, i, c, v, j + 1, d1);
    super::btrun::lemma_exec_b_split(is, c0, wm, i, j + 1);
    assert(super::btsim::exec_b(is, c0, wm, i + (j + 1)) is Some);
    assert(d1.m.x[12] == wm.subj.len());
    lemma_way_window(is, wm, c0, i, c, v, j2, e);
    if e.m.pc == bail_pc() {
        return super::btnative::Way { j: j2, e, nx: super::btnative::Nx::Bail };
    }
    assert(d1.m.fa == d1.m.x[12] && d1.m.fb == d1.m.x[1]);
    assert(d1.m.x[1] == d1.m.x[12]);
    assert(v.s.len() == v.whole.len());
    reveal(super::btnative::prefix_of);
    assert(v.s =~= v.whole);
    assert(st =~= Seq::<ChoiceC>::empty());
    super::btnative::lemma_vm_back_none(p, l, v, vm, f);
    assert(super::btnative::at_next(e, vm, p, l, v));
    // BT-scs-u part b: backtracking onto no frame reads nothing.
    if l.bail {
        reveal_with_fuel(super::btutf::reads_back, 1);
        assert(super::btutf::reads_back(p, v, st, f));
    }
    super::btnative::Way { j: j2, e, nx: super::btnative::Nx::Next }
}

/// [`own_backs`] from its arms: no frame ([`lemma_scs_back_empty`], the
/// next start's guard), a restore marker ([`lemma_scs_back_rs`]), a
/// closed frame or a scan_substring's mark ([`lemma_scs_back_mark`]);
/// no other top is outside [`ord_top`] ([`lemma_scs_tops`]).
pub(crate) proof fn lemma_own_backs(is: Seq<Insn>, wm: super::btsim::BMem, c0: super::btsim::Bm, p: Program<u8>, l: BtLay)
    requires
        super::btsim::bt_code(is, p, l),
        l.scs,
        super::btnative::reps_all(is, wm, p, l),
        runs_ok(is, wm, c0),
        x12_runs(is, wm, c0),
        c0.blk[super::btenc::B_NOTEOL as int] == 0,
        wm.subj.len() < 0x8000_0000_0000_0000,
        wm.subj.len() < usize::MAX,
    ensures
        own_backs(is, wm, c0, p, l),
{
    assert forall|i: nat, c: super::btsim::Bm, v: crate::vm::spec::AttemptView<u8>, st: Seq<ChoiceC>, f: nat|
        #![trigger super::btsim::exec_b(is, c0, wm, i), super::btnative::at_back(c, super::btnative::vmem(wm, v), p, l, v, st, f)]
        super::btsim::exec_b(is, c0, wm, i) == Some(c) && super::btnative::at_back(
            c,
            super::btnative::vmem(wm, v),
            p,
            l,
            v,
            st,
            f,
        ) && v.whole == wm.subj && !ord_top(p, st) implies exists|w: super::btnative::Way|
            #[trigger] super::btnative::way_ok(
                is,
                super::btnative::vmem(wm, v),
                p,
                l,
                v,
                c,
                w,
                super::btnative::back_t(p, l, v, super::btnative::vmem(wm, v), st, f),
            ) && super::btsim::exec_b(is, c, wm, w.j) == Some(w.e) && (l.bail ==> super::btnative::way_reads(
                p,
                v,
                w,
                super::btutf::reads_back(p, v, st, f),
            )) by {
        let vm = super::btnative::vmem(wm, v);
        if st.len() == 0 {
            let w = lemma_scs_back_empty(is, wm, c0, i, p, l, c, v, st, f);
        } else {
            super::btnative::lemma_stack_pop(c.fr, p, l, st);
            let fw = super::btnative::fw_l(l);
            lemma_scs_tops(is, p, l, c.fr, (st.len() - 1) * fw, st.last());
            if rs_fr(l, st.last()) {
                let w = lemma_scs_back_rs(is, wm, c0, i, p, l, c, v, st, f);
            } else if st.last() is Verb {
                // #2122: a cutting verb's choice point.
                let w = lemma_scs_back_verb(is, wm, c0, i, p, l, c, v, st, f);
            } else {
                let w = lemma_scs_back_mark(is, wm, c0, i, p, l, c, v, st, f);
            }
        }
    }
}

/// The top frames [`lemma_scs_back_ord`] takes: a choice point's, or a
/// repeat's but a `\R` one's or a variable-length lookbehind's retry.
pub(crate) open spec fn ord_top(p: Program<u8>, st: Seq<ChoiceC>) -> bool {
    st.len() >= 1 && (st.last() is At || (st.last() matches ChoiceC::Rep(y, _) && y.pc >= 0 && !(p.insts@[y.pc
        + 1] is AnyNewline) && !(p.insts@[y.pc + 1] is NlWide) && !(p.insts@[y.pc + 1] is ExtGrapheme) && !(p.insts@[y.pc + 1] is Literal)))
}

/// `btnative::scs_sim`'s back clause at every other top (this module's
/// and `btnapl`'s marks, the restore frames, the empty stack), over the
/// states the run from `c0` reaches: what is left to show of the
/// backtrack routine once [`lemma_scs_back_ord`] takes the [`ord_top`]
/// ones.
pub(crate) open spec fn own_backs(is: Seq<Insn>, wm: super::btsim::BMem, c0: super::btsim::Bm, p: Program<u8>, l: BtLay) -> bool {
    forall|i: nat, c: super::btsim::Bm, v: crate::vm::spec::AttemptView<u8>, st: Seq<ChoiceC>, f: nat|
        #![trigger super::btsim::exec_b(is, c0, wm, i), super::btnative::at_back(c, super::btnative::vmem(wm, v), p, l, v, st, f)]
        super::btsim::exec_b(is, c0, wm, i) == Some(c) && super::btnative::at_back(
            c,
            super::btnative::vmem(wm, v),
            p,
            l,
            v,
            st,
            f,
        ) && v.whole == wm.subj && !ord_top(p, st) ==> exists|w: super::btnative::Way|
            #[trigger] super::btnative::way_ok(
                is,
                super::btnative::vmem(wm, v),
                p,
                l,
                v,
                c,
                w,
                super::btnative::back_t(p, l, v, super::btnative::vmem(wm, v), st, f),
            ) && super::btsim::exec_b(is, c, wm, w.j) == Some(w.e) && (l.bail ==> super::btnative::way_reads(
                p,
                v,
                w,
                super::btutf::reads_back(p, v, st, f),
            ))
}

/// `btnative::scs_sim` from this module's templates' clauses
/// ([`own_heads`], [`own_backs`]): the ordinary templates' heads and tops
/// are [`lemma_scs_head_ord`]'s, [`lemma_scs_head_rep`]'s and
/// [`lemma_scs_back_ord`]'s (each over the window from x1 kept, main's
/// (A)), and the next start's clause is [`lemma_next_v0`]'s, from the call
/// words every reached state keeps ([`runs_ok`]).
pub(crate) proof fn lemma_scs_sim_from(
    is: Seq<Insn>,
    wm: super::btsim::BMem,
    c0: super::btsim::Bm,
    v0: crate::vm::spec::AttemptView<u8>,
    st0: Seq<ChoiceC>,
    p: Program<u8>,
    l: BtLay,
)
    requires
        super::btsim::bt_code(is, p, l),
        l.scs,
        super::btnative::reps_all(is, wm, p, l),
        runs_ok(is, wm, c0),
        super::btnative::rel_core(c0, wm, p, l, v0, st0),
        v0.whole == v0.s,
        forall|k: int| 0 <= k < p.insts@.len() ==> #[trigger] scs_inst(p, k),
        own_heads(is, wm, c0, p, l),
        own_backs(is, wm, c0, p, l),
    ensures
        super::btnative::scs_sim(is, wm, c0, v0, p, l),
{
    reveal(super::btnative::scs_sim);
    assert forall|i: nat, c: super::btsim::Bm, v: crate::vm::spec::AttemptView<u8>, cfg: crate::vm::spec::Config, st: Seq<ChoiceC>, f: nat|
        #![trigger super::btsim::exec_b(is, c0, wm, i), super::btnative::at_head(c, super::btnative::vmem(wm, v), p, l, v, cfg, st, f)]
        super::btsim::exec_b(is, c0, wm, i) == Some(c) && super::btnative::at_head(
            c,
            super::btnative::vmem(wm, v),
            p,
            l,
            v,
            cfg,
            st,
            f,
        ) && v.whole == wm.subj && !(p.insts@[cfg.pc] matches Inst::Jump(tt) && tt == cfg.pc + 1 && l.chg[cfg.pc] == 0)
            && !(p.insts@[cfg.pc] is Callout && l.chg[cfg.pc] == 0) implies exists|w: super::btnative::Way|
        #[trigger] super::btnative::way_ok(
            is,
            super::btnative::vmem(wm, v),
            p,
            l,
            v,
            c,
            w,
            super::btnative::run_t(p, l, v, super::btnative::vmem(wm, v), cfg, st, f),
        ) && super::btsim::exec_b(is, c, wm, w.j) == Some(w.e) && (l.bail ==> super::btnative::way_reads(
            p,
            v,
            w,
            super::btutf::reads_ascii(p, v, cfg, st, f),
        )) by {
        assert(scs_inst(p, cfg.pc));
        if x1_tmpl(p.insts@[cfg.pc]) {
            let w = lemma_scs_head_ord(is, wm, c0, i, p, l, c, v, cfg, st, f);
        } else if p.insts@[cfg.pc] is RepeatOne {
            let w = lemma_scs_head_rep(is, wm, c0, i, p, l, c, v, cfg, st, f);
        }
    }
    assert forall|i: nat, c: super::btsim::Bm, v: crate::vm::spec::AttemptView<u8>, st: Seq<ChoiceC>, f: nat|
        #![trigger super::btsim::exec_b(is, c0, wm, i), super::btnative::at_back(c, super::btnative::vmem(wm, v), p, l, v, st, f)]
        super::btsim::exec_b(is, c0, wm, i) == Some(c) && super::btnative::at_back(
            c,
            super::btnative::vmem(wm, v),
            p,
            l,
            v,
            st,
            f,
        ) && v.whole == wm.subj implies exists|w: super::btnative::Way|
        #[trigger] super::btnative::way_ok(
            is,
            super::btnative::vmem(wm, v),
            p,
            l,
            v,
            c,
            w,
            super::btnative::back_t(p, l, v, super::btnative::vmem(wm, v), st, f),
        ) && super::btsim::exec_b(is, c, wm, w.j) == Some(w.e) && (l.bail ==> super::btnative::way_reads(
            p,
            v,
            w,
            super::btutf::reads_back(p, v, st, f),
        )) by {
        if ord_top(p, st) {
            let w = lemma_scs_back_ord(is, wm, c0, i, p, l, c, v, st, f);
        }
    }
    assert forall|i: nat, e: super::btsim::Bm, v: crate::vm::spec::AttemptView<u8>|
        #![trigger super::btsim::exec_b(is, c0, wm, i), super::btnative::at_next(e, super::btnative::vmem(wm, v), p, l, v)]
        super::btsim::exec_b(is, c0, wm, i) == Some(e) && super::btnative::at_next(e, super::btnative::vmem(wm, v), p, l, v)
            && v.whole == wm.subj implies super::btnative::at_next(e, wm, p, l, v0) by {
        assert(run_ok_at(is, e, c0, wm));
        lemma_next_v0(e, wm, p, l, v, c0, v0, st0);
    }
}

/// `btnative::scs_sim` of an attempt's run from `c0` at the whole view
/// `v0`: [`lemma_scs_sim_from`] with [`lemma_own_heads`] and
/// [`lemma_own_backs`]; the call's NOTEOL is off (`rel_core`'s call words
/// at the whole view, [`vs_inv`]), the subject's length `rel_core`'s.
/// What is left for `btnative::lemma_search` (step 5): [`runs_ok`]
/// ([`lemma_runs_ok_entry`]) and [`x12_runs`] ([`lemma_x12_runs_entry`],
/// from the x12 stub's `btcheck::x12_ok`, [`lemma_bt_x12`]). An empty
/// stack at a narrowed view bails at the next start's guard
/// ([`lemma_scs_back_empty`]; main's Q5 (a)).
pub(crate) proof fn lemma_scs_sim(
    is: Seq<Insn>,
    wm: super::btsim::BMem,
    c0: super::btsim::Bm,
    v0: crate::vm::spec::AttemptView<u8>,
    st0: Seq<ChoiceC>,
    p: Program<u8>,
    l: BtLay,
)
    requires
        super::btsim::bt_code(is, p, l),
        l.scs,
        super::btnative::reps_all(is, wm, p, l),
        runs_ok(is, wm, c0),
        super::btnative::rel_core(c0, wm, p, l, v0, st0),
        v0.whole == v0.s,
        x12_runs(is, wm, c0),
    ensures
        super::btnative::scs_sim(is, wm, c0, v0, p, l),
{
    assert(l.scs ==> scs_adm(p, l));
    reveal(scs_adm);
    lemma_vs_inv_at(l, v0);
    assert(c0.blk[super::btenc::B_NOTEOL as int] == 0);
    lemma_own_heads(is, wm, c0, p, l);
    lemma_own_backs(is, wm, c0, p, l);
    lemma_scs_sim_from(is, wm, c0, v0, st0, p, l);
}

// ---- The dispatch: what the shared one-line arms call ----

/// The instruction at `k` has this module's template, in a layout with
/// the flag set: a scan_substring's `LookStart` (`spec_scs::scs_at`), or
/// a `LookEnd` whose data word names a scan_substring's `LookStart`
/// ([`send_ok`] asks that it ends here), no one-step lookaround's. A
/// positive group lookaround's `LookEnd` (#2108 item 2) is `btnaplg`'s
/// (`btnaplg::gend_at`). `btnapl`'s dispatch checks it first (a
/// scan_substring layout has btnapl's flag too, for its closed spans,
/// with the bail class or without it since BT-scs-u part b).
pub(crate) open spec fn own_s(p: Program<u8>, l: BtLay, k: int) -> bool {
    l.scs && l.napl && (crate::vm::spec_scs::scs_at(p, k) || (0 <= k < p.insts@.len() && p.insts@[k] is LookEnd
        && !(k >= 2 && crate::vm::spec::look1_at(p, k - 2)) && k < l.dw.len() && crate::vm::spec_scs::scs_at(p, l.dw[k])))
}

/// The restore site's facts: an ordinary site ([`rsite`]) below the
/// closed one, keyed to the program's `Match` (whose resume arm,
/// `btsim::resume_insns`', is [`rs_res_insns`]).
pub(crate) open spec fn rsite_ok(p: Program<u8>, l: BtLay) -> bool {
    &&& 2 <= l.c0 <= super::btsim::nsites(l)
    &&& 0 <= l.sitek[rsite(l)] < p.insts@.len()
    &&& p.insts@[l.sitek[rsite(l)]] is Match
}

/// The `Match` at `k` holds the restore site (`btsim::inst_ok`'s `Match`
/// arm's other case).
pub(crate) open spec fn rsite_at(p: Program<u8>, l: BtLay, k: int) -> bool {
    l.scs && l.site[k] == rsite(l) && rsite_ok(p, l)
}

/// [`own_s`], [`scs_ok`] and [`rsite_at`] read no mode
/// (`btsim::lemma_inst_nonutf`, which hides them, for its headroom).
#[verifier::spinoff_prover]
pub(crate) proof fn lemma_scs_nonutf(p: Program<u8>, l: BtLay, k: int)
    ensures
        own_s(super::btsim::nonutf(p), l, k) == own_s(p, l, k),
        scs_ok(super::btsim::nonutf(p), l, k) == scs_ok(p, l, k),
        rsite_at(super::btsim::nonutf(p), l, k) == rsite_at(p, l, k),
{
    let q = super::btsim::nonutf(p);
    assert(q.insts == p.insts && q.lists == p.lists && q.captures == p.captures);
    assert(scs_groups(q, k) == scs_groups(p, k));
}

/// What the layout gives both of this module's templates (with the bail
/// class too since BT-scs-u part b): btnapl's flag, the mark sites' bounds, the restore and the closed
/// sites below 0x100.
pub(crate) open spec fn scs_lay_ok(p: Program<u8>, l: BtLay) -> bool {
    &&& l.napl
    &&& 0 <= l.m0 <= l.l0 <= super::btsim::nsites(l)
    &&& l.l0 < 0x100
    &&& l.c0 <= 0x100
    &&& rsite_ok(p, l)
    &&& super::btnapl::csite_ok(p, l)
}

/// What a scan_substring's `LookStart` at `k` needs (`btsim::inst_ok`'s
/// arm, [`own_s`]): something after it, [`scs_lay_ok`], its mark's site
/// below 0x100, a list of one to 64 groups, each a capture's.
pub(crate) open spec fn sstart_ok(p: Program<u8>, l: BtLay, k: int) -> bool {
    let gs = scs_groups(p, k);
    &&& k + 1 < p.insts@.len()
    &&& (p.insts@[k]->LookStart_end as int) + 1 < p.insts@.len()
    &&& scs_lay_ok(p, l)
    &&& 0 <= l.site[k] < super::btsim::nsites(l)
    &&& l.site[k] < 0x100
    &&& 1 <= gs.len() <= 64
    &&& forall|j: int| 0 <= j < gs.len() ==> #[trigger] gs[j] <= p.captures && gs[j] <= MAX_CAPS
}

/// What a scan_substring's `LookEnd` at `k` needs (`btsim::inst_ok`'s
/// arm, [`own_s`]): something after it, [`scs_lay_ok`], no site or the
/// closed site, and its `LookStart` in its data word, a scan_substring's
/// ending here, with its mark's site below 0x100.
pub(crate) open spec fn send_ok(p: Program<u8>, l: BtLay, k: int) -> bool {
    let j = l.dw[k];
    &&& k + 1 < p.insts@.len()
    &&& scs_lay_ok(p, l)
    &&& l.site[k] == -1 || l.site[k] == super::btnapl::csite(l)
    &&& 0 <= j < k
    &&& crate::vm::spec_scs::scs_at(p, j)
    &&& p.insts@[j]->end as int == k
    &&& 0 <= l.site[j] < super::btsim::nsites(l)
    &&& l.site[j] < 0x100
    &&& l.l0 < super::btsim::nsites(l)
}

/// `btsim::inst_ok`'s arm for an instruction with this module's template.
pub(crate) open spec fn scs_ok(p: Program<u8>, l: BtLay, k: int) -> bool {
    if p.insts@[k] is LookStart {
        sstart_ok(p, l, k)
    } else {
        send_ok(p, l, k)
    }
}

/// The template at `q` past its head's charge of an instruction at `k`
/// with this module's template ([`own_s`]): `btsim::body_insns`' arm.
pub(crate) open spec fn body_s(p: Program<u8>, l: BtLay, k: int, q: int) -> Seq<Insn> {
    if p.insts@[k] is LookStart {
        sstart_insns(p, l, k, q)
    } else {
        send_insns(q, l, l.site[l.dw[k]], l.heads[k + 1])
    }
}

/// [`body_s`]' words.
pub(crate) open spec fn body_s_len(p: Program<u8>, l: BtLay, k: int) -> int {
    if p.insts@[k] is LookStart {
        sstart_len(l, scs_groups(p, k).len() as int)
    } else {
        send_len(l)
    }
}

/// [`body_s`]' facts: `btcert::body_f`'s arm.
pub(crate) open spec fn body_s_f(p: Program<u8>, l: BtLay, k: int) -> Seq<Facts> {
    if p.insts@[k] is LookStart {
        sstart_f(l, scs_groups(p, k).len() as int)
    } else {
        send_f(l)
    }
}

/// [`body_s`], its words and its facts are of one length, the facts from
/// `btcert::bd` at a `LookStart` and from `btcert::hd` at a `LookEnd`.
pub(crate) proof fn lemma_body_s_len(p: Program<u8>, l: BtLay, k: int, q: int)
    requires
        0 <= nv(l),
    ensures
        body_s(p, l, k, q).len() == body_s_len(p, l, k),
        body_s_f(p, l, k).len() == body_s_len(p, l, k),
        body_s_len(p, l, k) > 0,
        body_s_f(p, l, k)[0] == (if p.insts@[k] is LookStart {
            bd()
        } else {
            hd()
        }),
{
    let m = scs_groups(p, k).len() as int;
    assert(push_f(l, bd()).len() == push_len(l));
    if p.insts@[k] is LookStart {
        lemma_sstart_len(p, l, k, q);
        assert(super::btcert::same(6 * m, bd()).len() == 6 * m);
        assert(sstart_f(l, m).len() == sstart_len(l, m));
    } else {
        lemma_send_len(q, l, l.site[l.dw[k]], l.heads[k + 1]);
        assert(send_f(l).len() == send_len(l));
    }
}

/// An instruction's template at `q` with this module's template
/// ([`own_s`], [`body_s`]) is certified: `btcert::lemma_body`'s arm.
/// The caller gives what `btcert::body_pre` holds of it.
#[verifier::spinoff_prover]
pub(crate) proof fn lemma_body_s_cert(is: Seq<Insn>, fs: Seq<Facts>, sh: Shape, l: BtLay, p: Program<u8>, k: int, q: int)
    requires
        lctx(is, fs, sh, l),
        sh.x12,
        0 <= k < p.insts@.len(),
        own_s(p, l, k),
        scs_ok(p, l, k),
        l.nslots == 2 * (p.captures + 1),
        0 <= l.nregs,
        sh.bw as int == super::btsim::d0(l) + l.data.len(),
        8 <= q,
        at_code(is, q, body_s(p, l, k, q)),
        at_f(fs, q, body_s_f(p, l, k)),
        q + body_s_len(p, l, k) <= l.back,
        l.heads[k + 1] == q + body_s_len(p, l, k),
        fs[l.heads[k + 1]] == hd(),
    ensures
        forall|x: int| q <= x < q + body_s_len(p, l, k) ==> #[trigger] lok(is, fs, sh, x),
{
    let e = l.heads[k + 1];
    assert(B_ZERO < sh.bw);
    if p.insts@[k] is LookStart {
        let gs = scs_groups(p, k);
        assert(sstart_ok(p, l, k));
        assert forall|j: int| 0 <= j < gs.len() implies V0 + 2 * (#[trigger] gs[j]) + 1 < sh.bw by {
            assert(gs[j] <= p.captures);
            assert(super::btsim::d0(l) >= V0 + l.nslots + l.nregs + 1);
        }
        lemma_sstart_cert(is, fs, sh, l, p, k, q);
    } else {
        assert(send_ok(p, l, k));
        lemma_send_cert(is, fs, sh, l, q, l.site[l.dw[k]], e);
    }
}

/// An instruction's template at `q` with this module's template keeps
/// the flags rule: `btemit::flags::lemma_body`'s arm.
pub(crate) proof fn lemma_body_s_flags(is: Seq<Insn>, p: Program<u8>, l: BtLay, k: int, q: int)
    requires
        super::btemit::flags::bx(is),
        1 <= nv(l),
        0 <= k,
        0 <= q,
        at_code(is, q, body_s(p, l, k, q)),
        lab(is, l.heads[k + 1]),
        lab(is, l.back),
    ensures
        aflags_in(is, q, q + body_s_len(p, l, k)),
        lab(is, q),
{
    if p.insts@[k] is LookStart {
        lemma_sstart_flags(is, p, l, k, q);
    } else {
        lemma_send_flags(is, l, q, l.site[l.dw[k]], l.heads[k + 1]);
    }
}

/// An instruction's template with this module's template is
/// `btlowered::lowered`: `btlowered::lemma_tmpl`'s arm.
pub(crate) proof fn lemma_body_s_lowered(p: Program<u8>, l: BtLay, k: int, q: int)
    requires
        0 <= k < p.insts@.len(),
        scs_ok(p, l, k),
        super::btsim::nsites(l) <= 1023,
    ensures
        super::btlowered::lowered(body_s(p, l, k, q), super::btlowered::cx(l)),
{
    if p.insts@[k] is LookStart {
        lemma_sstart_lowered(p, l, k, q);
    } else {
        lemma_send_lowered(q, l, l.site[l.dw[k]], l.heads[k + 1]);
    }
}

// ---- The dispatch, computed ----

/// The layout's flag (`BtLay.scs`), computed: `BtLayout.scs`, which
/// `btvalidate::layout_base` sets.
pub(crate) fn scs_flag(l: &BtLayout) -> (r: bool)
    ensures
        r == l.lay().scs,
{
    l.scs
}

/// [`own_s`], computed.
pub(crate) fn own_s_x(p: &Program<u8>, l: &BtLayout, k: usize) -> (r: bool)
    requires
        k < p.insts@.len(),
    ensures
        r == own_s(*p, l.lay(), k as int),
{
    scs_flag(l) && l.napl && (scs_at_x(p, k) || (matches!(p.insts[k], Inst::LookEnd) && !(k >= 2
        && super::btenc::look1_x(p, k - 2)) && k < l.dw.len() && scs_at_x(p, l.dw[k] as usize)))
}

/// [`rsite_ok`], computed.
fn rsite_ok_x(p: &Program<u8>, l: &BtLayout) -> (r: bool)
    requires
        l.sized(*p),
    ensures
        r == rsite_ok(*p, l.lay()),
{
    let ghost lay = l.lay();
    if l.c0 < 2 || l.c0 as usize > l.sitek.len() {
        return false;
    }
    let s = l.sitek[(l.c0 - 2) as usize];
    assert(lay.sitek[rsite(lay)] == s as int);
    s < p.insts.len() && matches!(p.insts[s], Inst::Match)
}

/// [`rsite_at`], computed.
pub(crate) fn rsite_at_x(p: &Program<u8>, l: &BtLayout, k: usize) -> (r: bool)
    requires
        l.sized(*p),
        k < p.insts@.len(),
    ensures
        r == rsite_at(*p, l.lay(), k as int),
{
    let ghost lay = l.lay();
    let site = l.site[k];
    assert(lay.site[k as int] == if site == u32::MAX { -1int } else { site as int });
    scs_flag(l) && l.c0 >= 2 && site != u32::MAX && site == l.c0 - 2 && rsite_ok_x(p, l)
}

/// [`inst_ok`](super::btsim::inst_ok) of the `Match` at `k`: no site, or
/// the restore site ([`rsite_at`]), computed. On a prover of its own,
/// apart from `btvalidate::inst_ok_core` (headroom beside BT-mark part 3).
#[verifier::spinoff_prover]
pub(crate) fn match_inst_ok_x(p: &Program<u8>, l: &BtLayout, k: usize) -> (r: bool)
    requires
        l.sized(*p),
        k < p.insts@.len(),
        p.insts@[k as int] is Match,
    ensures
        r == super::btsim::inst_ok(*p, l.lay(), k as int),
{
    proof {
        reveal(super::btsim::inst_ok);
    }
    let ghost lay = l.lay();
    let site = l.site[k];
    assert(lay.site[k as int] == if site == u32::MAX { -1int } else { site as int });
    site == u32::MAX || rsite_at_x(p, l, k)
}

/// [`scs_lay_ok`], computed.
fn scs_lay_ok_x(p: &Program<u8>, l: &BtLayout) -> (r: bool)
    requires
        l.sized(*p),
    ensures
        r == scs_lay_ok(*p, l.lay()),
{
    let ns = l.sitek.len();
    l.napl && l.m0 <= l.l0 && (l.l0 as usize) <= ns && l.l0 < 0x100 && l.c0 <= 0x100 && rsite_ok_x(p, l)
        && super::btnapl::csite_ok_x(p, l)
}

/// [`scs_ok`], computed, for an instruction with this module's template.
pub(crate) fn scs_ok_x(p: &Program<u8>, l: &BtLayout, k: usize) -> (r: bool)
    requires
        l.sized(*p),
        k < p.insts@.len(),
    ensures
        r == scs_ok(*p, l.lay(), k as int),
{
    let ghost lay = l.lay();
    let n = p.insts.len();
    let ns = l.sitek.len();
    if k + 1 >= n || !scs_lay_ok_x(p, l) {
        return false;
    }
    match p.insts[k] {
        Inst::LookStart { look, end, .. } => {
            let site = l.site[k];
            assert(lay.site[k as int] == if site == u32::MAX { -1int } else { site as int });
            if end as usize >= n - 1 || site == u32::MAX || site as usize >= ns || site >= 0x100 {
                return false;
            }
            let list = match look.kind {
                LookKind::ScanSubstring { list } => list as usize,
                _ => {
                    assert(scs_groups(*p, k as int).len() == 0);
                    return false;
                },
            };
            if list >= p.lists.len() {
                assert(scs_groups(*p, k as int).len() == 0);
                return false;
            }
            let gs = &p.lists[list];
            assert(gs@ == scs_groups(*p, k as int));
            if gs.len() < 1 || gs.len() > 64 {
                return false;
            }
            let mut i = 0;
            while i < gs.len()
                invariant
                    i <= gs@.len(),
                    gs@ == scs_groups(*p, k as int),
                    forall|j: int| 0 <= j < i ==> #[trigger] gs@[j] <= p.captures && gs@[j] <= MAX_CAPS,
                decreases gs@.len() - i,
            {
                if gs[i] > p.captures || gs[i] > MAX_CAPS {
                    assert(!sstart_ok(*p, lay, k as int));
                    return false;
                }
                i += 1;
            }
            true
        },
        _ => {
            let site = l.site[k];
            assert(lay.site[k as int] == if site == u32::MAX { -1int } else { site as int });
            if !(site == u32::MAX || (l.c0 >= 1 && site == l.c0 - 1)) {
                return false;
            }
            let j = l.dw[k] as usize;
            assert(lay.dw[k as int] == j as int);
            if j >= k || !scs_at_x(p, j) {
                return false;
            }
            let sj = l.site[j];
            assert(lay.site[j as int] == if sj == u32::MAX { -1int } else { sj as int });
            match p.insts[j] {
                Inst::LookStart { end, .. } => end as usize == k && sj != u32::MAX && (sj as usize) < ns && sj < 0x100
                    && (l.l0 as usize) < ns,
                _ => false,
            }
        },
    }
}

/// [`body_s_len`], computed.
pub(crate) fn body_s_len_x(p: &Program<u8>, l: &BtLayout, k: usize) -> (r: usize)
    requires
        l.sized(*p),
        k < p.insts@.len(),
        scs_ok(*p, l.lay(), k as int),
    ensures
        r as int == body_s_len(*p, l.lay(), k as int),
        r <= 0x1000,
{
    let pl = 11 + 2 * (nv_x(l) as usize);
    match p.insts[k] {
        Inst::LookStart { look, .. } => {
            let list = match look.kind {
                LookKind::ScanSubstring { list } => list as usize,
                _ => 0,
            };
            let m = if list < p.lists.len() {
                p.lists[list].len()
            } else {
                0
            };
            assert(m as int == scs_groups(*p, k as int).len());
            24 + 6 * m + 2 * pl
        },
        _ => 72 + 2 * pl,
    }
}

/// Appends [`body_s`] for the instruction at `k` ([`own_s`]) at `q` to
/// `out`: the place function's arm.
pub(crate) fn body_s_b(out: &mut Ops, p: &Program<u8>, l: &BtLayout, k: usize, q: usize)
    requires
        l.sized(*p),
        k < p.insts@.len(),
        own_s(*p, l.lay(), k as int),
        scs_ok(*p, l.lay(), k as int),
        q < 0x0800_0010,
        l.back < 0x1000_0000,
        old(out).low(),
    ensures
        final(out).low(),
        final(out)@ == old(out)@ + body_s(*p, l.lay(), k as int, q as int),
{
    let ghost lay = l.lay();
    proof {
        assert(lay.c0 == l.c0 as int);
    }
    if matches!(p.insts[k], Inst::LookStart { .. }) {
        proof {
            let gs = scs_groups(*p, k as int);
            assert(sstart_ok(*p, lay, k as int));
            assert forall|i: int| 0 <= i < gs.len() implies #[trigger] gs[i] <= MAX_CAPS by {
                assert(gs[i] <= p.captures);
            }
            assert(lay.site[k as int] == l.site@[k as int] as int);
        }
        sstart_b(out, p, l, k, q);
    } else {
        let j = l.dw[k] as usize;
        let ms = l.site[j];
        proof {
            assert(send_ok(*p, lay, k as int));
            assert(lay.dw[k as int] == j as int);
            assert(lay.site[j as int] == ms as int);
            assert(lay.heads[k + 1] == l.heads@[k + 1] as int);
        }
        send_b(out, q, l, ms, l.heads[k + 1]);
    }
}

// ---- x12_ok (QB (c)): the facts past the entry leave no call unloaded ----

/// No facts of `s` say the calls are still to be loaded
/// (`btcheck::Facts::fresh8`): every facts family past the entry and its
/// stub, so `btcheck::x12_edge` holds at their words from `ok_bt` alone
/// ([`lemma_x12_edge_nf8`]); the global `x12_ok` of a layout that sets
/// `Shape::x12` (QB (c)).
pub(crate) open spec fn nf8(s: Seq<Facts>) -> bool {
    forall|j: int| 0 <= j < s.len() ==> !(#[trigger] s[j]).fresh8
}

/// [`nf8`] of two parts is of the whole.
pub(crate) proof fn lemma_nf8_add(a: Seq<Facts>, b: Seq<Facts>)
    requires
        nf8(a),
        nf8(b),
    ensures
        nf8(a + b),
{
    assert forall|j: int| 0 <= j < (a + b).len() implies !(#[trigger] (a + b)[j]).fresh8 by {
        if j < a.len() {
            assert((a + b)[j] == a[j]);
        } else {
            assert((a + b)[j] == b[j - a.len()]);
        }
    }
}

/// [`nf8`] of the families built from one facts value without the entry's
/// fact: `same`, a charge's, a unit test's, a peek's, the match's. On a
/// prover of its own: in the module's shared query it went from 0.6% to
/// past its rlimit with an unrelated change beside it (#2097).
#[verifier::spinoff_prover]
pub(crate) proof fn lemma_nf8_base(n: int, c: int, f: Facts, ins: Seq<bool>, nc: int, bb: bool)
    requires
        !f.fresh8,
    ensures
        nf8(super::btcert::same(n, f)),
        nf8(chg_f(c, f)),
        nf8(super::btcert::ut_f(ins, nc, bb, f)),
        nf8(super::btcert::peek_f(nc, bb, f)),
        nf8(super::btcert::match_f(f)),
{
    // Each family in its own query (#2122: one query over all five ran
    // out of its rlimit).
    assert(nf8(super::btcert::same(n, f)));
    assert(nf8(chg_f(c, f)));
    assert(nf8(super::btcert::ut_f(ins, nc, bb, f))) by {
        reveal(super::btcert::ut_f);
    }
    assert(nf8(super::btcert::peek_f(nc, bb, f)));
    assert(nf8(super::btcert::match_f(f)));
}

/// [`nf8`] of a push's facts from `f`.
pub(crate) proof fn lemma_nf8_push(l: BtLay, f: Facts)
    requires
        !f.fresh8,
    ensures
        nf8(push_f(l, f)),
{
}

/// [`nf8`] of a local item's unit tests.
pub(crate) proof fn lemma_nf8_units(sets: Seq<Seq<bool>>, j: int, n: int, bb: bool)
    ensures
        nf8(super::btcert::units_f(sets, j, n, bb)),
    decreases sets.len() - j,
{
    if !(j >= sets.len() || j < 0) {
        lemma_nf8_base(0, 0, bd(), sets[j], n, bb);
        lemma_nf8_units(sets, j + 1, n, bb);
        lemma_nf8_add(super::btcert::ut_f(sets[j], n, bb, bd()), super::btcert::units_f(sets, j + 1, n, bb));
    }
}

/// [`nf8`] of a one-step lookaround's unit tests (`btcert::lunits_f`).
proof fn lemma_nf8_lunits(sets: Seq<Seq<bool>>, j: int, n: int, bb: bool)
    ensures
        nf8(super::btcert::lunits_f(sets, j, n, bb)),
    decreases sets.len() - j,
{
    if !(j >= sets.len() || j < 0) {
        let a = super::btcert::lut_f(sets[j], n, bb, bd());
        assert(nf8(a)) by {
            reveal(super::btcert::lut_f);
        }
        lemma_nf8_lunits(sets, j + 1, n, bb);
        lemma_nf8_add(a, super::btcert::lunits_f(sets, j + 1, n, bb));
    }
}

/// [`nf8`] of a one-step lookahead's template facts or its `LookEnd`'s
/// (`btcert::look1_f`, #2047), or a lookbehind's ([`x1_look`], #2108).
proof fn lemma_nf8_look1(p: Program<u8>, l: BtLay, k: int)
    requires
        0 <= k < p.insts@.len(),
        x1_look(p, k),
    ensures
        nf8(super::btcert::look_f(p, l, k)),
{
    if let Inst::LookStart { look, .. } = p.insts@[k] {
        let a = super::btcert::look_at_f(look, l.ncl, l.bail, super::btlookn::look1_wide(p, k));
        if look.kind is Behind {
            // A lookbehind's floor check, and with the bail class its
            // guard; not the wide guard's (`x1_look`, #2108).
            assert(!super::btlookn::look1_wide(p, k));
            if l.bail {
                let g = super::btcert::lut_f(super::btsim::gset(l.ncl), l.ncl, l.bail, bd());
                assert(nf8(g)) by {
                    reveal(super::btcert::lut_f);
                }
                lemma_nf8_base(5, 0, bd(), seq![], 0, false);
                lemma_nf8_add(super::btcert::same(5, bd()), g);
                lemma_nf8_add(super::btcert::same(5, bd()) + g, seq![bd()]);
                assert(a == super::btcert::same(5, bd()) + g + seq![bd()]);
            } else {
                assert(a == super::btcert::same(4, bd()));
                lemma_nf8_base(4, 0, bd(), seq![], 0, false);
            }
        } else {
            assert(a == super::btcert::same(1, bd()));
            lemma_nf8_base(1, 0, bd(), seq![], 0, false);
        }
        let u = super::btcert::lunits_f(l.ins[k + 1], 0, l.ncl, l.bail);
        lemma_nf8_lunits(l.ins[k + 1], 0, l.ncl, l.bail);
        lemma_nf8_add(a, u);
        lemma_nf8_add(a + u, seq![bd()]);
    }
}

/// [`nf8`] of a `RepeatOne`'s forward template's facts.
proof fn lemma_nf8_rep(l: BtLay, k: int, mode: crate::vm::prog::RepeatMode, pk: bool)
    ensures
        nf8(super::btcert::rep_f(l, k, mode, pk)),
{
    let ins = l.ins[k + 1][0];
    lemma_nf8_base(0, 0, lp(), ins, l.ncl, l.bail);
    lemma_nf8_push(l, lp());
    let a = super::btcert::ut_f(ins, l.ncl, l.bail, lp());
    let pt = super::btcert::pk_tail_f(l.ncl, l.bail, pk);
    assert(nf8(pt));
    let o = super::btcert::ut_out(lp());
    if mode == crate::vm::prog::RepeatMode::Lazy {
        lemma_nf8_add(seq![bd(), lp()], a);
        lemma_nf8_add(seq![bd(), lp()] + a, seq![o, o]);
        lemma_nf8_add(seq![bd(), lp()] + a + seq![o, o], pt);
        lemma_nf8_add(seq![bd(), lp()] + a + seq![o, o] + pt, seq![lp(), lp()]);
        lemma_nf8_add(seq![bd(), lp()] + a + seq![o, o] + pt + seq![lp(), lp()], push_f(l, lp()));
        lemma_nf8_add(seq![bd(), lp()] + a + seq![o, o] + pt + seq![lp(), lp()] + push_f(l, lp()), seq![hd()]);
    } else {
        let g = if mode == crate::vm::prog::RepeatMode::Greedy {
            seq![super::btcert::fx2f(lp())] + push_f(l, lp())
        } else {
            seq![]
        };
        lemma_nf8_add(seq![super::btcert::fx2f(lp())], push_f(l, lp()));
        assert(nf8(g));
        let x = seq![lp(), lp(), lp(), super::btcert::fx2f(lp())];
        lemma_nf8_add(seq![bd(), bd(), lp()], a);
        lemma_nf8_add(seq![bd(), bd(), lp()] + a, seq![o, o]);
        lemma_nf8_add(seq![bd(), bd(), lp()] + a + seq![o, o], pt);
        lemma_nf8_add(seq![bd(), bd(), lp()] + a + seq![o, o] + pt, x);
        lemma_nf8_add(seq![bd(), bd(), lp()] + a + seq![o, o] + pt + x, g);
        lemma_nf8_add(seq![bd(), bd(), lp()] + a + seq![o, o] + pt + x + g, seq![hd()]);
    }
}

/// [`nf8`] of a positive group lookaround's start's facts
/// (`btcert::group_f`; with the bail class a lookbehind's wide guard's
/// too, `btcert::gwide_f`, BT-scs-lbg, #2396), and of a `LookEnd`'s with
/// `btnapl`'s template but this module's (`btnapl::end_f`:
/// `btnaplg::gend_f`, or `btnapl::end_f_l`) (#2108 item 2).
proof fn lemma_nf8_g(p: Program<u8>, l: BtLay, k: int)
    ensures
        p.insts@[k] is LookStart ==> nf8(super::btcert::group_f(p, l, k)),
        nf8(super::btnaplg::gend_f()),
        nf8(super::btnapl::end_f_l(l)),
{
    lemma_nf8_push(l, bd());
    lemma_nf8_base(5, 0, bd(), seq![], 0, false);
    lemma_nf8_base(0, 1, hd(), seq![], 0, false);
    let s = super::btnapl::scan_n_f();
    assert(nf8(s));
    let g = Facts { le: false, ..gf() };
    let tl = seq![gf(), gf(), gf(), gf(), gf(), g, Facts { fc: true, fx2: true, ..g }, Facts { fc: true, fx2: true, ..gf() }];
    assert(nf8(tl));
    lemma_nf8_add(s, tl);
    assert(super::btnaplg::gend_f() =~= s + tl);
    let r = super::btreccert::rloop_f();
    assert(nf8(r));
    lemma_nf8_add(s + tl, r);
    lemma_nf8_add(s + tl + r, chg_f(1, hd()));
    lemma_nf8_add(s + tl + r + chg_f(1, hd()), push_f(l, bd()));
    lemma_nf8_add(s + tl + r + chg_f(1, hd()) + push_f(l, bd()), seq![rs()]);
    assert(super::btnapl::end_f_l(l) =~= s + tl + r + chg_f(1, hd()) + push_f(l, bd()) + seq![rs()]);
    if p.insts@[k] is LookStart {
        let m = super::btcert::gmove_f();
        assert(nf8(m));
        let b5 = super::btcert::same(5, bd()) + seq![Facts { f151: true, ..bd() }];
        lemma_nf8_add(super::btcert::same(5, bd()), seq![Facts { f151: true, ..bd() }]);
        lemma_nf8_add(b5, push_f(l, bd()));
        lemma_nf8_add(b5 + push_f(l, bd()), m);
        lemma_nf8_add(push_f(l, bd()), seq![rs()]);
        if let Inst::LookStart { look, .. } = p.insts@[k] {
            if let LookKind::Behind { max, .. } = look.kind {
                if super::btsim::gwide(l, max) {
                    // BT-scs-lbg (#2396): the wide guard's facts.
                    reveal(super::btcert::gwide_f);
                    let gs = super::btlookn::gsets(max as int, l.ncl);
                    let u = super::btcert::lunits_f(gs, 0, l.ncl, l.bail);
                    lemma_nf8_lunits(gs, 0, l.ncl, l.bail);
                    lemma_nf8_add(seq![bd()], u);
                    lemma_nf8_add(seq![bd()] + u, seq![bd()]);
                    let w = super::btlookn::wguard_f(max as int, l.ncl, l.bail);
                    assert(w =~= seq![bd()] + u + seq![bd()]);
                    let ld = super::btcert::same(super::btsim::rk(l), bd());
                    lemma_nf8_base(super::btsim::rk(l), 0, bd(), seq![], 0, false);
                    lemma_nf8_add(b5, w);
                    lemma_nf8_add(b5 + w, ld);
                    lemma_nf8_add(b5 + w + ld, push_f(l, bd()));
                    lemma_nf8_add(b5 + w + ld + push_f(l, bd()), m);
                    assert(super::btcert::gwide_f(l, max) =~= b5 + w + ld + push_f(l, bd()) + m);
                }
            }
        }
    }
}

/// [`nf8`] of this module's templates' facts ([`body_s_f`]).
proof fn lemma_nf8_s(p: Program<u8>, l: BtLay, k: int)
    ensures
        nf8(body_s_f(p, l, k)),
{
    lemma_nf8_push(l, bd());
    if p.insts@[k] is LookStart {
        let m = scs_groups(p, k).len() as int;
        lemma_nf8_base(6 * m, 2, bd(), seq![], 0, false);
        lemma_nf8_base(0, 1, rs(), seq![], 0, false);
        let a = chg_f(2, bd()) + super::btcert::same(6 * m, bd());
        lemma_nf8_add(chg_f(2, bd()), super::btcert::same(6 * m, bd()));
        assert(nf8(smid_f()));
        assert(nf8(sgm_f()));
        assert(nf8(stail_f()));
        lemma_nf8_add(a, smid_f());
        lemma_nf8_add(a + smid_f(), push_f(l, bd()));
        lemma_nf8_add(a + smid_f() + push_f(l, bd()), sgm_f());
        lemma_nf8_add(a + smid_f() + push_f(l, bd()) + sgm_f(), chg_f(1, rs()));
        lemma_nf8_add(a + smid_f() + push_f(l, bd()) + sgm_f() + chg_f(1, rs()), push_f(l, bd()));
        lemma_nf8_add(a + smid_f() + push_f(l, bd()) + sgm_f() + chg_f(1, rs()) + push_f(l, bd()), stail_f());
    } else {
        lemma_nf8_base(0, 1, hd(), seq![], 0, false);
        let s = super::btnapl::scan_n_f();
        let r = super::btreccert::rloop_f();
        assert(nf8(s));
        assert(nf8(r));
        assert(nf8(emid_f1()));
        assert(nf8(emid_f2()));
        assert(nf8(eback_f())) by {
            lemma_nf8_add(seq![Facts { le: false, ..gf() }, Facts { le: false, ..gf() }], eput_f());
        }
        let a = chg_f(1, hd()) + push_f(l, bd());
        lemma_nf8_add(chg_f(1, hd()), push_f(l, bd()));
        lemma_nf8_add(a, s);
        lemma_nf8_add(a + s, emid_f1());
        lemma_nf8_add(a + s + emid_f1(), emid_f2());
        lemma_nf8_add(a + s + emid_f1() + emid_f2(), eback_f());
        lemma_nf8_add(a + s + emid_f1() + emid_f2() + eback_f(), r);
        lemma_nf8_add(a + s + emid_f1() + emid_f2() + eback_f() + r, chg_f(1, hd()));
        lemma_nf8_add(a + s + emid_f1() + emid_f2() + eback_f() + r + chg_f(1, hd()), push_f(l, bd()));
        lemma_nf8_add(a + s + emid_f1() + emid_f2() + eback_f() + r + chg_f(1, hd()) + push_f(l, bd()), seq![rs()]);
    }
}

/// [`nf8`] of a probe's facts (`btcert::pa_f`, `pb_f`) and of `\Z`'s
/// test's (`btcert::zed_f`): #2047's anchors.
proof fn lemma_nf8_probes(ins: Seq<bool>, n: int, bb: bool)
    ensures
        nf8(super::btcert::pa_f(ins, n, bb)),
        nf8(super::btcert::pb_f(ins, n, bb)),
        nf8(super::btcert::zed_f(ins, n, bb)),
{
    let m = 1 + super::btsim::bk(bb) + super::btsim::cls_len(ins, n);
    lemma_nf8_base(m, 0, super::btcert::fu(bd()), seq![], 0, false);
    let a = seq![bd(), super::btcert::fcf(bd()), Facts { lt: true, ..bd() }];
    assert(nf8(a));
    lemma_nf8_add(a, super::btcert::same(m, super::btcert::fu(bd())));
    let m2 = super::btsim::bk(bb) + super::btsim::cls_len(ins, n);
    lemma_nf8_base(m2, 0, super::btcert::cb(), seq![], 0, false);
    let b = seq![
        bd(),
        bd(),
        Facts { f151: true, ..bd() },
        Facts { l15: true, ..bd() },
        Facts { l15: true, b9: true, ..bd() },
    ];
    assert(nf8(b));
    lemma_nf8_add(b, super::btcert::same(m2, super::btcert::cb()));
    let z = seq![bd(), super::btcert::fcf(bd()), bd(), bd(), Facts { f151: true, ..bd() }];
    assert(nf8(z));
    lemma_nf8_add(z, super::btcert::pa_f(ins, n, bb));
}

/// [`nf8`] of an anchor's body facts (`btcert::anchor_f`, #2047).
proof fn lemma_nf8_anchor(l: BtLay, a: crate::vm::prog::Anchor, ins: Seq<bool>)
    ensures
        nf8(super::btcert::anchor_f(l, a, ins)),
{
    let n = l.ncl;
    let bb = l.bail;
    lemma_nf8_probes(ins, n, bb);
    let b2 = seq![bd(), bd()];
    assert(nf8(b2));
    assert(nf8(seq![bd(), super::btcert::fcf(bd())]));
    lemma_nf8_add(b2, seq![bd(), super::btcert::fcf(bd())]);
    lemma_nf8_add(b2, super::btcert::zed_f(ins, n, bb));
    lemma_nf8_add(super::btcert::pa_f(ins, n, bb), b2);
    if let crate::vm::prog::Anchor::CircMultiline { alt_circumflex } = a {
        let h = seq![bd(), bd(), bd(), bd()];
        assert(nf8(h));
        let mid: Seq<Facts> = if alt_circumflex {
            seq![]
        } else {
            seq![bd(), super::btcert::fcf(bd())]
        };
        assert(nf8(mid));
        lemma_nf8_base(0, 0, bd(), seq![], n, bb);
        let pk: Seq<Facts> = if super::btsim::cml_pk(alt_circumflex, bb) {
            super::btcert::peek_f(n, bb, bd())
        } else {
            seq![]
        };
        assert(nf8(pk));
        lemma_nf8_add(h, mid);
        lemma_nf8_add(h + mid, pk);
        lemma_nf8_add(h + mid + pk, super::btcert::pb_f(ins, n, bb));
    }
    assert(nf8(super::btcert::anchor_f(l, a, ins)));
}

/// [`nf8`] of a word boundary's body facts (`btcert::wb_f`, #2047).
proof fn lemma_nf8_wb(ins: Seq<bool>, n: int, bb: bool)
    ensures
        nf8(super::btcert::wb_f(ins, n, bb)),
{
    lemma_nf8_probes(ins, n, bb);
    let h = seq![bd(), bd(), super::btcert::fx2f(bd())];
    assert(nf8(h));
    lemma_nf8_add(h, super::btcert::pb_f(ins, n, bb));
    lemma_nf8_add(h + super::btcert::pb_f(ins, n, bb), super::btcert::pa_f(ins, n, bb));
    lemma_nf8_add(
        h + super::btcert::pb_f(ins, n, bb) + super::btcert::pa_f(ins, n, bb),
        super::btcert::pa_f(ins, n, bb),
    );
}

/// [`nf8`] of a case-sensitive backreference's facts (#2097).
proof fn lemma_nf8_ref(unset: bool, bb: bool)
    ensures
        nf8(super::btcert::ref_f(unset, bb)),
{
    let n = if unset {
        14int
    } else {
        10int
    };
    lemma_nf8_base(n, 0, bd(), seq![], 0, false);
    assert(nf8(super::btcert::ref_loop_f(bb)));
    lemma_nf8_add(super::btcert::same(n, bd()), super::btcert::ref_loop_f(bb));
}

/// [`nf8`] of the body facts of an instruction a scan_substring's
/// program may hold ([`scs_inst`]), a lookaround's being this module's
/// ([`own_s`]).
pub(crate) proof fn lemma_nf8_body(p: Program<u8>, l: BtLay, k: int)
    requires
        0 <= k < p.insts@.len(),
        scs_inst(p, k),
        p.insts@[k] is LookStart || p.insts@[k] is LookEnd ==> own_s(p, l, k) || x1_look(p, k) || nf8_g_at(p, l, k),
        !super::btvlb::own_v(p, l, k),
    ensures
        nf8(super::btcert::body_f(p, l, k)),
{
    reveal(super::btcert::body_f);
    let i = p.insts@[k];
    lemma_nf8_push(l, bd());
    lemma_nf8_base(0, 0, bd(), seq![], l.ncl, l.bail);
    match i {
        Inst::Split { first, .. } => {
            lemma_nf8_add(push_f(l, bd()), if first as int != k + 1 {
                seq![rs()]
            } else {
                seq![]
            });
        },
        Inst::SetStart | Inst::Save(_) | Inst::Capture { .. } | Inst::RegSavePos { .. } | Inst::RegSet { .. } => {
            lemma_nf8_base(super::btcert::state_len(p, k), 0, bd(), seq![], 0, false);
        },
        Inst::RepeatOne { mode, .. } => {
            lemma_nf8_rep(l, k, mode, super::btsim::peeks(p.insts@[k + 1], l.bail));
        },
        Inst::LookStart { .. } | Inst::LookEnd => {
            if super::btsim::look1_part(p, k) {
                // A one-step lookahead's start or its `LookEnd` (#2047).
                lemma_nf8_look1(p, l, k);
            } else if own_s(p, l, k) {
                lemma_nf8_s(p, l, k);
            } else {
                // A positive group lookaround's start or a `LookEnd` of
                // `btnapl`'s (#2108 item 2).
                if p.insts@[k] is LookStart {
                    lemma_x1_grp(p, l, k);
                }
                lemma_nf8_g(p, l, k);
            }
        },
        Inst::Assert(a) => {
            lemma_nf8_anchor(l, a, l.ins[k][0]);
        },
        Inst::WordBoundary { .. } => {
            lemma_nf8_wb(l.ins[k][0], l.ncl, l.bail);
        },
        // A condition on the capture state, a counted group's test and its
        // increment (#2047).
        Inst::Cond { cond, .. } => {
            lemma_nf8_base(super::btsim::cond_len(super::btsim::cond_groups(p, cond).len() as int), 0, bd(), seq![], 0, false);
        },
        Inst::Repeat { greedy, .. } => {
            lemma_nf8_base(7, 0, bd(), seq![], 0, false);
            lemma_nf8_add(super::btcert::same(7, bd()), push_f(l, bd()));
            lemma_nf8_add(super::btcert::same(7, bd()) + push_f(l, bd()), if greedy {
                seq![]
            } else {
                seq![rs()]
            });
        },
        Inst::RegIncr { .. } => {
            lemma_nf8_base(10, 0, bd(), seq![], 0, false);
        },
        // A case-sensitive backreference (#2097).
        Inst::Backref { .. } => {
            lemma_nf8_ref(super::btsim::ref_u(l, super::btsim::unset_ok(p)), l.bail);
        },
        // A cutting verb (#2122): its frame's push (`btcert::verb_f`).
        Inst::Verb { .. } => {
            reveal(super::btcert::verb_f);
            assert(cut_verb(i));
            assert(crate::vm::spec::mark_name(p, k) is None);
            assert(!crate::vm::spec::accept_at(p, k));
            lemma_nf8_add(push_f(l, bd()), seq![rs()]);
        },
        _ => {
            if super::btcrlf::crlf_inst(p, i) {
                super::btcrlf::lemma_crlf_nf8();
            } else if crate::vm::spec::local_item(i) {
                lemma_nf8_units(l.ins[k], 0, l.ncl, super::btnarrow::ibail(p, l, k));
                lemma_nf8_add(
                    super::btcert::units_f(l.ins[k], 0, l.ncl, super::btnarrow::ibail(p, l, k)),
                    super::btcert::pk_f(i, l.ncl, l.bail),
                );
            }
        },
    }
}

/// What [`lemma_nf8_tmpls`] and [`lemma_nf8_ress`] ask of every
/// instruction of a scan_substring's program: [`scs_inst`], its
/// lookarounds this module's ([`own_s`]) or a one-step lookahead's
/// ([`x1_look`], #2047) and none a variable-length lookbehind's
/// (`btvlb::own_v`), in a `spec_scs::scs_prog` program (whose verbs have
/// no boundary, #2122).
pub(crate) open spec fn nf8_prog(p: Program<u8>, l: BtLay) -> bool {
    &&& crate::vm::spec_scs::scs_prog(p)
    &&& forall|j: int|
        0 <= j < p.insts@.len() ==> #[trigger] scs_inst(p, j) && (p.insts@[j] is LookStart || p.insts@[j] is LookEnd
            ==> own_s(p, l, j) || x1_look(p, j) || nf8_g_at(p, l, j)) && !super::btvlb::own_v(p, l, j)
}

/// The lookaround parts of a scan_substring's program that are neither
/// this module's nor a one-step lookaround's (#2108 item 2): a positive
/// group lookaround's start ([`x1_grp`]), or a `LookEnd` with `btnapl`'s
/// template (in a layout with its flag; with the bail class too since
/// BT-scs-u part b).
pub(crate) open spec fn nf8_g_at(p: Program<u8>, l: BtLay, k: int) -> bool {
    x1_grp(p, l, k) || (p.insts@[k] is LookEnd && l.napl)
}

/// [`nf8`] of the templates' facts from `k` on.
pub(crate) proof fn lemma_nf8_tmpls(p: Program<u8>, l: BtLay, k: int)
    requires
        nf8_prog(p, l),
    ensures
        nf8(super::btcert::tmpls_f(p, l, k)),
    decreases p.insts@.len() - k,
{
    if 0 <= k < p.insts@.len() {
        reveal(super::btcert::tmpl_f);
        assert(scs_inst(p, k));
        lemma_nf8_base(0, l.chg[k], hd(), seq![], 0, false);
        lemma_nf8_body(p, l, k);
        lemma_nf8_add(chg_f(l.chg[k], hd()), super::btcert::body_f(p, l, k));
        lemma_nf8_tmpls(p, l, k + 1);
        lemma_nf8_add(super::btcert::tmpl_f(p, l, k), super::btcert::tmpls_f(p, l, k + 1));
    }
}

/// [`nf8`] of the resume facts of an instruction of a scan_substring's
/// program.
proof fn lemma_nf8_res(p: Program<u8>, l: BtLay, k: int)
    requires
        0 <= k < p.insts@.len(),
        scs_inst(p, k),
        !super::btvlb::own_v(p, l, k),
        crate::vm::spec_scs::scs_prog(p),
    ensures
        nf8(super::btcert::res_f(p, l, k)),
{
    reveal(super::btcert::res_f);
    lemma_nf8_push(l, bd());
    lemma_nf8_base(0, 1, rs(), seq![], 0, false);
    let i = p.insts@[k];
    match i {
        Inst::RepeatOne { max, mode, .. } => {
            let b = if mode == crate::vm::prog::RepeatMode::Lazy {
                let ins = l.ins[k + 1][0];
                let pk = super::btsim::peeks(p.insts@[k + 1], l.bail);
                lemma_nf8_base(0, 0, bd(), ins, l.ncl, l.bail);
                let u = super::btcert::ut_f(ins, l.ncl, l.bail, bd());
                let rc = super::btcert::res_cnt_f(l.ncl, l.bail, pk, max != u32::MAX);
                assert(nf8(rc)) by {
                    let a = if pk {
                        super::btcert::peek_f(l.ncl, l.bail, bd())
                    } else {
                        seq![]
                    };
                    let b2 = if max != u32::MAX {
                        if pk {
                            seq![bd(), bd()]
                        } else {
                            seq![super::btcert::ut_out(bd()), super::btcert::ut_out(bd())]
                        }
                    } else {
                        seq![]
                    };
                    lemma_nf8_add(a, b2);
                }
                lemma_nf8_add(seq![bd()], u);
                lemma_nf8_add(seq![bd()] + u, rc);
                lemma_nf8_add(seq![bd()] + u + rc, push_f(l, bd()));
                lemma_nf8_add(seq![bd()] + u + rc + push_f(l, bd()), seq![rs()]);
                seq![bd()] + u + rc + push_f(l, bd()) + seq![rs()]
            } else {
                let x = seq![
                    bd(),
                    super::btcert::fx2f(bd()),
                    Facts { nz: true, ..bd() },
                    bd(),
                    super::btcert::fx2f(bd()),
                ];
                lemma_nf8_add(x, push_f(l, bd()));
                lemma_nf8_add(x + push_f(l, bd()), seq![rs()]);
                x + push_f(l, bd()) + seq![rs()]
            };
            lemma_nf8_add(chg_f(1, rs()), b);
        },
        Inst::LookStart { .. } | Inst::AtomicStart => {
            lemma_nf8_add(chg_f(1, rs()), seq![bd()]);
        },
        Inst::LookEnd | Inst::Match => {
            lemma_nf8_add(chg_f(1, rs()), seq![bd()]);
            assert(nf8(rs_res_f())) by {
                let f3 = Facts { e11: true, ..rs() };
                let f4 = Facts { le: false, ..f3 };
                let a = seq![rs(), rs(), Facts { f11: true, ..rs() }, f3, f4, Facts { fc: true, fx2: true, ..f4 }];
                lemma_nf8_add(a, chg_f(1, rs()));
                lemma_nf8_add(a + chg_f(1, rs()), seq![bd()]);
            }
        },
        // A cutting verb (#2122): with no boundary and no recursion, its
        // charge and its end (`btcert::verb_res_f`).
        Inst::Verb { .. } => {
            crate::vm::spec_scs::lemma_scs_prog(p);
            assert(cut_verb(i));
            assert(crate::vm::spec::verb_kind(p, k) is Some);
            assert(crate::vm::spec::rv_verb(p, k));
            crate::vm::spec::lemma_rv_scope(p, k);
            super::btscope::lemma_vscope_m(p, l.ctx, k);
            let n = if crate::vm::spec::verb_kind_m(p, k) == Some(crate::vm::spec::VerbKind::Skip) {
                4
            } else {
                3
            };
            lemma_nf8_base(n, 0, bd(), seq![], 0, false);
            lemma_nf8_add(chg_f(1, rs()), super::btcert::same(n, bd()));
        },
        _ => {},
    }
}

/// [`nf8`] of the backtrack routine's parts around the entry's stub
/// (`btcert::back_f`): the pop, the restore and dispatch, the next start,
/// the skip, the start's reads and the start.
pub(crate) proof fn lemma_nf8_back(l: BtLay)
    ensures
        nf8(super::btcert::pop_f()),
        nf8(super::btcert::same(4 + 2 * nv(l) + super::btsim::disp_len(l), super::btcert::bk())),
        nf8(super::btcert::nx_f()),
        nf8(super::btcert::skip_f(l)),
        nf8(super::btcert::sread_f(l)),
        nf8(super::btcert::same(super::btcert::start_len(l), bd())),
{
    lemma_nf8_base(4 + 2 * nv(l) + super::btsim::disp_len(l), 0, super::btcert::bk(), seq![], 0, false);
    lemma_nf8_base(super::btcert::start_len(l), 0, bd(), seq![], 0, false);
    if l.skip.len() > 0 {
        let v = super::btcert::vs_f(l);
        assert(nf8(v));
        let n = super::btsim::skip_rej(0, l) - 3 - super::btsim::vec_len(l);
        lemma_nf8_base(n, 0, super::btcert::fu(hd()), seq![], 0, false);
        let a = seq![hd()] + v;
        lemma_nf8_add(seq![hd()], v);
        let b = seq![hd(), super::btcert::fcf(hd()), Facts { lt: true, ..hd() }];
        lemma_nf8_add(a, b);
        lemma_nf8_add(a + b, super::btcert::same(n, super::btcert::fu(hd())));
        let c = seq![super::btcert::ut_out(hd()), hd(), super::btcert::fx2f(hd()), hd(), Facts { s8: true, ..hd() }];
        lemma_nf8_add(a + b + super::btcert::same(n, super::btcert::fu(hd())), c);
    }
}

/// `btcheck::t_regs` from facts without `fresh8` gives none.
#[verifier::spinoff_prover]
proof fn lemma_t_regs_nf8(f: Facts, i: Insn)
    requires
        !f.fresh8,
    ensures
        !super::btcheck::t_regs(f, i).fresh8,
{
    // One form at a time, each in its own query (as
    // `btcheck::lemma_transfer_credit`).
    let t = super::btcheck::t_regs(f, i);
    if i is LdrbSubject {
        assert(!t.fresh8) by {}
    } else if i is LdrbTable {
        assert(!t.fresh8) by {}
    } else if i is FrLdr {
        assert(!t.fresh8) by {}
    } else {
        assert(!t.fresh8) by {}
    }
}

/// No step from facts without `fresh8` gives facts with it.
#[verifier::spinoff_prover]
pub(crate) proof fn lemma_transfer_nf8(f: Facts, i: Insn, tk: bool, sh: Shape)
    requires
        !f.fresh8,
    ensures
        !super::btcheck::transfer(f, i, tk, sh).fresh8,
{
    // The parts on queries of their own.
    hide(super::btcheck::t_frame);
    hide(super::btcheck::t_regs);
    hide(super::btcheck::t_cond);
    let t = super::btcheck::transfer(f, i, tk, sh);
    if let Insn::BCond { cond, .. } = i {
        lemma_t_cond_nf8(f, cond, tk);
    } else if i is LdrBlk || i is Movz || i is AddImm || i is SubImm || i is Mov || i is SubsW8 {
        lemma_t_frame_nf8(f, i, sh);
    } else if let Insn::CbX { nz, .. } = i {
        // `cbnz x9`'s alignment fact (BT-link) touches no other.
        assert(!super::btcheck::t_cbx9(f, nz, tk).fresh8) by {
            reveal(super::btcheck::t_cbx9);
        }
    } else {
        lemma_t_regs_nf8(f, i);
    }
}

/// `btcheck::t_cond` from facts without `fresh8` gives none.
proof fn lemma_t_cond_nf8(f: Facts, c: Cond, tk: bool)
    requires
        !f.fresh8,
    ensures
        !super::btcheck::t_cond(f, c, tk).fresh8,
{
}

/// `btcheck::t_frame` from facts without `fresh8` gives none.
#[verifier::spinoff_prover]
proof fn lemma_t_frame_nf8(f: Facts, i: Insn, sh: Shape)
    requires
        !f.fresh8,
    ensures
        !super::btcheck::t_frame(f, i, sh).fresh8,
{
    // Each helper on its own (`btcheck::set_r` and the rest).
    hide(super::btcheck::set_r);
    hide(super::btcheck::set16a);
    hide(super::btcheck::set16s);
    hide(super::btcheck::fold_add);
    hide(super::btcheck::moved6);
    hide(super::btcheck::moved1);
    hide(super::btcheck::charged8);
    hide(super::btcheck::back2);
    hide(super::btcheck::lost0);
    let t = super::btcheck::t_frame(f, i, sh);
    if let Insn::LdrBlk { t: r, .. } = i {
        if r == 2 {
            assert(!super::btcheck::back2(f).fresh8) by {
                reveal(super::btcheck::back2);
            }
        } else if r != 8 {
            assert(!super::btcheck::set_r(f, r as int).fresh8) by {
                reveal(super::btcheck::set_r);
            }
        }
    } else if let Insn::Movz { t: r, .. } = i {
        assert(!super::btcheck::lost0(f).fresh8) by {
            reveal(super::btcheck::lost0);
        }
        assert(!super::btcheck::set_r(f, 11).fresh8) by {
            reveal(super::btcheck::set_r);
        }
    } else if let Insn::AddImm { d, n, imm } = i {
        assert(!super::btcheck::set16a(f, imm as int == super::btcheck::fsb(sh)).fresh8) by {
            reveal(super::btcheck::set16a);
        }
        assert(!super::btcheck::set_r(f, 15).fresh8) by {
            reveal(super::btcheck::set_r);
        }
        assert(!super::btcheck::fold_add(f, d, n, imm).fresh8) by {
            reveal(super::btcheck::fold_add);
        }
    } else if let Insn::SubImm { d, imm, .. } = i {
        assert(!super::btcheck::set16s(f, imm as int == super::btcheck::fsb(sh)).fresh8) by {
            reveal(super::btcheck::set16s);
        }
        assert(!super::btcheck::set_r(f, d as int).fresh8) by {
            reveal(super::btcheck::set_r);
        }
    } else if i is Mov {
        assert(!super::btcheck::moved6(f).fresh8) by {
            reveal(super::btcheck::moved6);
        }
        assert(!super::btcheck::moved1(f).fresh8) by {
            reveal(super::btcheck::moved1);
        }
    } else if i is SubsW8 {
        assert(!super::btcheck::charged8(f).fresh8) by {
            reveal(super::btcheck::charged8);
        }
    }
    assert(!t.fresh8);
}

/// `btcheck::x12_edge` at a word whose facts have no `fresh8`: certified
/// (`ok_bt`), it loads no calls (which asks `fresh8`), and no edge from
/// it gives `fresh8` back ([`lemma_transfer_nf8`]).
pub(crate) proof fn lemma_x12_edge_nf8(is: Seq<Insn>, fs: Seq<Facts>, sh: Shape, pc: int)
    requires
        0 <= pc < is.len(),
        super::btcheck::ok_bt(fs[pc], is[pc], sh),
        !fs[pc].fresh8,
    ensures
        super::btcheck::x12_edge(is, fs, sh, pc),
{
    lemma_transfer_nf8(fs[pc], is[pc], false, sh);
    lemma_transfer_nf8(fs[pc], is[pc], true, sh);
}

/// [`nf8`] of the resume templates' facts from `k` on.
pub(crate) proof fn lemma_nf8_ress(p: Program<u8>, l: BtLay, k: int)
    requires
        nf8_prog(p, l),
    ensures
        nf8(super::btcert::ress_f(p, l, k)),
    decreases p.insts@.len() - k,
{
    if 0 <= k < p.insts@.len() {
        assert(scs_inst(p, k));
        if l.site[k] != -1 {
            lemma_nf8_res(p, l, k);
        }
        lemma_nf8_ress(p, l, k + 1);
        lemma_nf8_add(super::btcert::res_or(p, l, k), super::btcert::ress_f(p, l, k + 1));
    }
}

/// [`scs_adm`] gives [`nf8_prog`]: every instruction is [`scs_inst`], so
/// every `LookStart` a scan_substring's ([`own_s`]), every `LookEnd` too
/// (no one-step lookaround), and none a variable-length lookbehind's.
#[verifier::spinoff_prover]
pub(crate) proof fn lemma_nf8_prog(p: Program<u8>, l: BtLay)
    requires
        l.scs,
        scs_adm(p, l),
    ensures
        nf8_prog(p, l),
{
    reveal(scs_adm);
    crate::vm::spec_scs::lemma_scs_prog(p);
    let n = p.insts@.len() as int;
    assert forall|j: int| 0 <= j < n implies #[trigger] scs_inst(p, j) && (p.insts@[j] is LookStart
        || p.insts@[j] is LookEnd ==> own_s(p, l, j) || x1_look(p, j) || nf8_g_at(p, l, j)) && !super::btvlb::own_v(
        p,
        l,
        j,
    ) by {
        assert(scs_inst(p, j));
        if p.insts@[j] is LookEnd {
            let d = l.dw[j];
            if 0 <= d < j {
                assert(scs_inst(p, d));
            }
        }
    }
}

/// BT-scs (main's QB (c)): `btcheck::x12_ok` of the code of a layout
/// that narrows the view, with the facts `btcert::bt_facts`. Only the
/// entry and the entry's stub's copy and load have the calls still to be
/// loaded (`btcheck::Facts::fresh8`, [`lemma_x12_facts`]); their edges by
/// hand, every other word's from `ok_bt` ([`lemma_x12_edges`]).
#[verifier::spinoff_prover]
pub(crate) proof fn lemma_bt_x12(is: Seq<Insn>, p: Program<u8>, l: BtLay, sh: Shape)
    requires
        super::btsim::bt_code_u(is, p, l),
        super::btcert::bt_exact(is, p, l),
        sh.fw as int == 4 + nv(l),
        sh.bw as int == super::btsim::d0(l) + l.data.len(),
        sh.slo == B_END,
        sh.shi as int == super::btsim::d0(l),
        l.scs,
        sh.x12,
    ensures
        super::btcheck::x12_ok(is, super::btcert::bt_facts(is, p, l, sh), sh),
{
    super::btcert::lemma_bt_cert(is, p, l, sh);
    let fs = super::btcert::bt_facts(is, p, l, sh);
    super::btcert::lemma_charges_c(p, l);
    assert(super::btcert::heads_ok(p, l));
    super::btcert::lemma_tmpls_len(p, l, 0);
    assert(scs_adm(p, l));
    lemma_nf8_prog(p, l);
    lemma_nf8_tmpls(p, l, 0);
    lemma_nf8_ress(p, l, 0);
    lemma_x12_facts(fs, l, super::btcert::tmpls_f(p, l, 0), super::btcert::ress_f(p, l, 0));
    // The entry's words and the stub's.
    let pro = super::btsim::prologue_insns(l);
    super::btcert::lemma_exits(is, l);
    assert(at_code(is, 0, pro));
    super::btrun::lemma_next_at(is, l);
    lemma_x12_edges(is, fs, sh, l);
}

/// [`lemma_bt_x12`]'s facts: of `btcert::bt_facts` of a layout that
/// narrows the view (the prologue's, the templates' `t`, the backtrack
/// routine's, the resume templates' `r`), only the entry's two and the
/// stub's copy and load have `fresh8` ([`nf8`] of the rest).
proof fn lemma_x12_facts(fs: Seq<Facts>, l: BtLay, t: Seq<Facts>, r: Seq<Facts>)
    requires
        l.scs,
        0 <= l.ncl,
        l.nslots >= 0 && l.nregs >= 0,
        fs == super::btcert::pro_f(l) + t + super::btcert::back_f(l) + r,
        t.len() == l.back - 10,
        nf8(t),
        nf8(r),
    ensures
        forall|pc: int|
            0 <= pc < fs.len() && (#[trigger] fs[pc]).fresh8 ==> pc < 2 || pc == super::btsim::stub_pc(l) || pc
                == super::btsim::stub_pc(l) + 1,
        fs[0] == super::btcheck::entry_facts(),
        fs[1] == super::btcheck::entry_facts(),
        fs[super::btsim::stub_pc(l)] == x12_stub_f()[0],
        fs[super::btsim::stub_pc(l) + 1] == x12_stub_f()[1],
        fs[super::btsim::stub_pc(l) + 2] == hd(),
{
    lemma_nf8_back(l);
    let a = super::btcert::pro_f(l);
    let b = super::btcert::back_f(l);
    let b1 = super::btcert::pop_f() + super::btcert::same(
        4 + 2 * nv(l) + super::btsim::disp_len(l),
        super::btcert::bk(),
    );
    let st = x12_stub_f() + scs_guard_f();
    let b2 = super::btcert::nx_f() + super::btcert::skip_f(l) + super::btcert::sread_f(l) + super::btcert::same(
        super::btcert::start_len(l),
        bd(),
    );
    reveal(super::btcert::back_f);
    assert(b == b1 + st + b2);
    lemma_nf8_add(super::btcert::pop_f(), super::btcert::same(4 + 2 * nv(l) + super::btsim::disp_len(l), super::btcert::bk()));
    lemma_nf8_add(super::btcert::nx_f(), super::btcert::skip_f(l));
    lemma_nf8_add(super::btcert::nx_f() + super::btcert::skip_f(l), super::btcert::sread_f(l));
    lemma_nf8_add(
        super::btcert::nx_f() + super::btcert::skip_f(l) + super::btcert::sread_f(l),
        super::btcert::same(super::btcert::start_len(l), bd()),
    );
    let sp = super::btsim::stub_pc(l);
    assert(a.len() == 10);
    assert(b1.len() == 11 + 2 * nv(l) + super::btsim::disp_len(l));
    assert(st.len() == x12_stub_len() + 2);
    assert(sp == 10 + t.len() + b1.len());
    let z = 10 + t.len();
    assert forall|pc: int| 0 <= pc < fs.len() && (#[trigger] fs[pc]).fresh8 implies pc < 2 || pc == sp || pc == sp + 1 by {
        if pc < 10 {
            assert(fs[pc] == a[pc]);
        } else if pc < z {
            assert(fs[pc] == t[pc - 10]);
        } else if pc < z + b.len() {
            let x = pc - z;
            assert(fs[pc] == b[x]);
            if x < b1.len() {
                assert(b[x] == b1[x]);
            } else if x < b1.len() + st.len() {
                assert(b[x] == st[x - b1.len()]);
            } else {
                assert(b[x] == b2[x - b1.len() - st.len()]);
            }
        } else {
            assert(fs[pc] == r[pc - z - b.len()]);
        }
    }
    assert(fs[0] == a[0] && fs[1] == a[1]);
    let y = b1.len() as int;
    assert(fs[sp] == b[y] && b[y] == st[0]);
    assert(fs[sp + 1] == b[y + 1] && b[y + 1] == st[1]);
    assert(fs[sp + 2] == b[y + 2] && b[y + 2] == st[2]);
}

/// [`lemma_bt_x12`]'s edges: `btcheck::x12_edge` at the entry's two
/// words (`bti`, `b` to the stub) and the stub's copy and load by their
/// words, and at every other word, whose facts have no `fresh8`, from
/// `ok_bt` ([`lemma_x12_edge_nf8`]).
proof fn lemma_x12_edges(is: Seq<Insn>, fs: Seq<Facts>, sh: Shape, l: BtLay)
    requires
        l.scs,
        fs.len() == is.len(),
        forall|pc: int| 0 <= pc < is.len() ==> super::btcheck::ok_bt(#[trigger] fs[pc], is[pc], sh),
        forall|pc: int|
            0 <= pc < fs.len() && (#[trigger] fs[pc]).fresh8 ==> pc < 2 || pc == super::btsim::stub_pc(l) || pc
                == super::btsim::stub_pc(l) + 1,
        fs[0] == super::btcheck::entry_facts(),
        fs[1] == super::btcheck::entry_facts(),
        fs[super::btsim::stub_pc(l)] == x12_stub_f()[0],
        fs[super::btsim::stub_pc(l) + 1] == x12_stub_f()[1],
        fs[super::btsim::stub_pc(l) + 2] == hd(),
        at_code(is, 0, super::btsim::prologue_insns(l)),
        at_code(is, super::btsim::stub_pc(l), super::btsim::stub_insns(super::btsim::stub_pc(l), l)),
        super::btsim::stub_pc(l) + 2 < is.len() <= 0x3_FFFF,
    ensures
        super::btcheck::x12_ok(is, fs, sh),
{
    let pro = super::btsim::prologue_insns(l);
    super::btrun::lemma_at(is, 0, pro, 0);
    super::btrun::lemma_at(is, 0, pro, 1);
    lemma_br(1, super::btsim::entry_pc(l));
    let sp = super::btsim::stub_pc(l);
    let sb = x12_stub_insns(sp, super::btsim::stub_to(l)) + scs_guard(sp + x12_stub_len());
    reveal(x12_stub_insns);
    super::btrun::lemma_at(is, sp, sb, 0);
    super::btrun::lemma_at(is, sp, sb, 1);
    assert forall|pc: int| 0 <= pc < is.len() implies #[trigger] super::btcheck::x12_edge(is, fs, sh, pc) by {
        if !fs[pc].fresh8 {
            lemma_x12_edge_nf8(is, fs, sh, pc);
        }
    }
}

/// Along a certified run, past a state whose facts have the calls loaded
/// (no `fresh8`) every state's facts have them loaded: each edge's facts
/// are under its step's (`btcheck::succ_bt`'s `sub`), and no step gives
/// `fresh8` back ([`lemma_transfer_nf8`]).
pub(crate) proof fn lemma_nf8_steps(
    ws: Seq<u32>,
    is: Seq<Insn>,
    fs: Seq<Facts>,
    sh: Shape,
    e: super::btcheck::BtEnv,
    m0: super::check::Mach,
    vs: Seq<int>,
    i: nat,
    k: nat,
)
    requires
        super::btcheck::cert_bt(ws, is, fs, sh),
        super::btcheck::entry_bt(m0, e),
        i <= k,
        super::check::run(is, m0, vs, i) is Some,
        !fs[super::check::run(is, m0, vs, i)->0.pc].fresh8,
        super::check::run(is, m0, vs, k) is Some,
    ensures
        !fs[super::check::run(is, m0, vs, k)->0.pc].fresh8,
    decreases k,
{
    if k > i {
        let j = (k - 1) as nat;
        assert(super::check::run(is, m0, vs, j) is Some);
        lemma_nf8_steps(ws, is, fs, sh, e, m0, vs, i, j);
        let p = super::check::run(is, m0, vs, j)->0;
        super::btcheck::lemma_cert_bt_safe(ws, is, fs, sh, e, m0, vs, j);
        let ins = is[p.pc];
        assert(super::btcheck::succ_bt(is, fs, sh, p.pc));
        assert(super::check::step(p, ins, vs[j as int]) == super::check::run(is, m0, vs, k));
        super::btcheck::lemma_next(is, fs, sh, p, vs[j as int]);
        lemma_transfer_nf8(fs[p.pc], ins, false, sh);
        lemma_transfer_nf8(fs[p.pc], ins, true, sh);
    }
}

/// Past the calls' load (`ldr w8`) of a certified run, the facts have
/// the calls loaded: the load's edge is under `btcheck::loaded8`.
pub(crate) proof fn lemma_nf8_ld8(
    ws: Seq<u32>,
    is: Seq<Insn>,
    fs: Seq<Facts>,
    sh: Shape,
    e: super::btcheck::BtEnv,
    m0: super::check::Mach,
    vs: Seq<int>,
    i: nat,
)
    requires
        super::btcheck::cert_bt(ws, is, fs, sh),
        super::btcheck::entry_bt(m0, e),
        super::check::run(is, m0, vs, i) is Some,
        super::check::run(is, m0, vs, i + 1) is Some,
        0 <= super::check::run(is, m0, vs, i)->0.pc < is.len(),
        is[super::check::run(is, m0, vs, i)->0.pc] matches Insn::LdrBlk { t, .. } && t == 8,
    ensures
        !fs[super::check::run(is, m0, vs, i + 1)->0.pc].fresh8,
{
    let p = super::check::run(is, m0, vs, i)->0;
    super::btcheck::lemma_cert_bt_safe(ws, is, fs, sh, e, m0, vs, i);
    let ins = is[p.pc];
    assert(super::btcheck::succ_bt(is, fs, sh, p.pc));
    assert(super::check::step(p, ins, vs[i as int]) == super::check::run(is, m0, vs, i + 1));
    super::btcheck::lemma_next(is, fs, sh, p, vs[i as int]);
}

/// [`x12_runs`] from a state `c` of a certified run from the entry, past
/// a state `c8` at the calls' load (`ldr w8`), for a layout whose x12
/// holds the whole length: every state past the load has no `fresh8`
/// ([`lemma_nf8_ld8`], [`lemma_nf8_steps`]), so `btcheck::holds_bt`'s x12
/// clause.
pub(crate) proof fn lemma_x12_runs_ld8(
    ws: Seq<u32>,
    is: Seq<Insn>,
    fs: Seq<Facts>,
    sh: Shape,
    e: super::btcheck::BtEnv,
    c0: super::btsim::Bm,
    mem: super::btsim::BMem,
    i8: nat,
    c8: super::btsim::Bm,
    i: nat,
    c: super::btsim::Bm,
)
    requires
        super::btcheck::cert_bt(ws, is, fs, sh),
        super::btcheck::entry_bt(c0.m, e),
        super::btsim::exec_b(is, c0, mem, i8) == Some(c8),
        0 <= c8.m.pc < is.len(),
        is[c8.m.pc] matches Insn::LdrBlk { t, .. } && t == 8,
        i8 < i,
        super::btsim::exec_b(is, c0, mem, i) == Some(c),
        e.len == mem.subj.len(),
        sh.x12,
    ensures
        x12_runs(is, mem, c),
{
    assert forall|j: nat| #[trigger] super::btsim::exec_b(is, c, mem, j) is Some implies super::btsim::exec_b(
        is,
        c,
        mem,
        j,
    )->0.m.x[12] == mem.subj.len() by {
        super::btrun::lemma_exec_b_split(is, c0, mem, i, j);
        let d = super::btsim::exec_b(is, c, mem, j)->0;
        let n = i + j;
        assert(super::btsim::exec_b(is, c0, mem, n) == Some(d));
        super::btrun::lemma_exec_b_split(is, c0, mem, i8 + 1, (n - i8 - 1) as nat);
        assert(super::btsim::exec_b(is, c0, mem, i8 + 1) is Some);
        super::btrun::lemma_exec_run(is, c0, mem, i8, n);
        super::btrun::lemma_exec_run(is, c0, mem, i8 + 1, n);
        super::btrun::lemma_exec_run(is, c0, mem, n, n);
        let vs = super::btrun::loads_b(is, c0, mem, n);
        lemma_nf8_ld8(ws, is, fs, sh, e, c0.m, vs, i8);
        lemma_nf8_steps(ws, is, fs, sh, e, c0.m, vs, i8 + 1, n);
        super::btcheck::lemma_cert_bt_safe(ws, is, fs, sh, e, c0.m, vs, n);
    }
}

/// [`vs_inv`] of a call's whole view with `NOTEOL` off and the subject
/// within the end.
pub(crate) proof fn lemma_vs_inv_whole(l: BtLay, v: crate::vm::spec::AttemptView<u8>)
    requires
        !v.noteol,
        v.whole == v.s,
        v.whole.len() <= v.end,
    ensures
        vs_inv(l, v),
{
    reveal(vs_inv);
}

/// JS3' from the entry of a layout that narrows the view
/// (`btnative::lemma_bt_native`'s arm; BT-scs), from `c1` past the
/// entry's `bti c`: `b` to the entry's stub ([`x12_stub_insns`]), x12 the
/// whole length, the calls and the heap figure, one call charged (none
/// left: a bail), and on to the first template, where the search starts
/// (`btnative::lemma_search`) with its run's facts: JS1's along it
/// ([`lemma_runs_ok_entry`]) and x12 the whole length past the calls'
/// load ([`lemma_x12_runs_ld8`]). The call's `NOTEOL` is off and its
/// subject within its end (the C side's premises for such a layout).
pub(crate) proof fn lemma_bt_entry_x12(
    ws: Seq<u32>,
    is: Seq<Insn>,
    fs: Seq<Facts>,
    sh: Shape,
    p: Program<u8>,
    l: BtLay,
    mem: super::btsim::BMem,
    v: crate::vm::spec::AttemptView<u8>,
    e: super::btcheck::BtEnv,
    c0: super::btsim::Bm,
    c1: super::btsim::Bm,
    m0: super::btsim::BMem,
    k: nat,
    d: super::btsim::Bm,
)
    requires
        super::btcheck::cert_bt(ws, is, fs, sh),
        super::btsim::bt_code(is, p, l),
        l.scs,
        l.skip.len() == 0,
        sh.x12,
        12 <= sh.slo,
        !v.noteol,
        v.whole.len() <= v.end,
        super::btcheck::entry_bt(c0.m, e),
        super::btnative::bt_entry(c0, mem, l, v, e, p),
        m0 == (super::btsim::BMem {
            at: c0.m.x[2],
            hi: c0.blk[super::btenc::B_HI as int],
            k: super::btnative::bt_fuel(c0) as int,
            ..mem
        }),
        at_code(is, 0, super::btsim::prologue_insns(l)),
        super::btsim::exec_b(is, c0, m0, 1) == Some(c1),
        c1.m.x == c0.m.x && c1.m.pc == 1 && c1.blk == c0.blk && c1.fr == c0.fr && c1.m.fa == c0.m.fa && c1.m.fb
            == c0.m.fb,
        super::btsim::exec_b(is, c0, m0, k) == Some(d),
        super::btnative::fin(is, d),
    ensures
        0 <= d.m.x[0] <= 3,
        d.m.x[0] != 2 ==> super::btnative::searched(
            p,
            v,
            m0.at,
            m0.hi,
            m0.k,
            d.m.x[0],
            d.blk[super::btenc::B_AT as int],
            super::btnative::found_of(d.blk, l),
            l.bail,
            l.ctx,
            super::btnative::vans(l, d.blk),
        ),
{
    let sp = super::btsim::stub_pc(l);
    let h0 = super::btsim::head0_pc();
    super::btrun::lemma_next_at(is, l);
    lemma_x12_stub_len(sp, h0);
    assert(super::btsim::stub_to(l) == h0);
    let a = x12_stub_insns(sp, h0);
    lemma_at_code_split(is, sp, a, scs_guard(sp + x12_stub_len()));
    reveal(x12_stub_insns);
    let h = seq![Insn::Mov { d: 12, s: 1 }, Insn::LdrBlk { t: 8, k: 0 }, Insn::LdrBlk { t: 13, k: 1 }];
    let ch = chg_insns(sp + 3, 1);
    let tl = seq![Insn::CmpX2X1, b_to(sp + 6, h0)];
    assert(a == h + ch + tl);
    lemma_at_code_split(is, sp, h + ch, tl);
    lemma_at_code_split(is, sp, h, ch);
    super::btrun::lemma_at(is, sp, h, 0);
    super::btrun::lemma_at(is, sp, h, 1);
    super::btrun::lemma_at(is, sp, h, 2);
    super::btrun::lemma_at(is, sp + 5, tl, 0);
    super::btrun::lemma_at(is, sp + 5, tl, 1);
    super::btrun::lemma_at(is, 0, super::btsim::prologue_insns(l), 1);
    assert(super::btsim::entry_pc(l) == sp);
    // The entry's `b` to the stub.
    super::btrun::lemma_s_b(is, c1, m0, sp);
    let c2 = super::btsim::exec_b(is, c1, m0, 1)->0;
    // x12 the whole length.
    super::btrun::lemma_s(is, c2, m0, Insn::Mov { d: 12, s: 1 });
    reveal(super::check::step_bt);
    let c3 = super::btsim::exec_b(is, c2, m0, 1)->0;
    assert(c3.m.x == c2.m.x.update(12, c2.m.x[1]) && c3.m.pc == sp + 1 && c3.blk == c2.blk && c3.fr == c2.fr);
    // The calls and the heap figure.
    super::btrun::lemma_s_ldr(is, c3, m0, 8, super::btenc::B_CALLS);
    let c4 = super::btsim::exec_b(is, c3, m0, 1)->0;
    super::btrun::lemma_s_ldr(is, c4, m0, 13, super::btenc::B_HEAP);
    let c5 = super::btsim::exec_b(is, c4, m0, 1)->0;
    super::btrun::lemma_then(is, c0, c1, c2, m0, 1, 1);
    super::btrun::lemma_then(is, c0, c2, c3, m0, 2, 1);
    super::btrun::lemma_then(is, c0, c3, c4, m0, 3, 1);
    super::btrun::lemma_then(is, c0, c4, c5, m0, 4, 1);
    assert(super::btrun::regs_ok(c5.m));
    // One call charged.
    let (jc, c6) = super::btrun::lemma_charge(is, c5, m0, sp + 3, 1);
    super::btrun::lemma_then(is, c0, c5, c6, m0, 5, jc);
    if c6.m.pc == bail_pc() {
        super::btnative::lemma_det(is, c0, m0, 7, c6, k, d);
        super::btnative::lemma_bail_ret(is, l, c6, m0, (k - 7) as nat, d);
        return;
    }
    super::btrun::lemma_s_cmp21(is, c6, m0);
    let c7 = super::btsim::exec_b(is, c6, m0, 1)->0;
    super::btrun::lemma_s_b(is, c7, m0, h0);
    let c8 = super::btsim::exec_b(is, c7, m0, 1)->0;
    super::btrun::lemma_then(is, c0, c6, c7, m0, 7, 1);
    super::btrun::lemma_then(is, c0, c7, c8, m0, 8, 1);
    // The first template's head.
    let at = c0.m.x[2];
    let f = super::btnative::bt_fuel(c0);
    let cfg0 = crate::vm::exec::start_config(p, at);
    let st0 = Seq::<ChoiceC>::empty();
    super::btnative::lemma_fw(l, 0);
    reveal(super::btsim::charges_ok);
    assert(super::btrun::regs_ok(c8.m));
    assert(super::check::w32(c8.m.x[8]) + 1 == f);
    super::btnative::lemma_prefix_refl(v.s);
    lemma_rs_inv_empty(l, v.whole.len() as int);
    lemma_vs_inv_whole(l, v);
    // BT-link S2: no recursion beside a scan_substring.
    super::btlink::lemma_rec_excl(is, p, l);
    assert(super::btnative::rel_core(c8, m0, p, l, v, st0));
    assert(super::btnative::at_head(c8, m0, p, l, v, cfg0, st0, super::check::w32(c8.m.x[8]) as nat));
    // The run's facts.
    lemma_runs_ok_entry(ws, is, fs, sh, e, c0, m0, 9, c8);
    lemma_x12_runs_ld8(ws, is, fs, sh, e, c0, m0, 3, c3, 9, c8);
    super::btnative::lemma_det(is, c0, m0, 9, c8, k, d);
    super::btnative::lemma_search(is, m0, p, l, v, c8, (k - 9) as nat, d);
}

/// [`x12_runs`] from a state `c` of a certified run from the entry whose
/// facts have the calls loaded, for a layout whose x12 holds the whole
/// length (`btcheck::Shape::x12`): every state past it has no `fresh8`
/// ([`lemma_nf8_steps`]), so `btcheck::holds_bt`'s x12 clause.
pub(crate) proof fn lemma_x12_runs_entry(
    ws: Seq<u32>,
    is: Seq<Insn>,
    fs: Seq<Facts>,
    sh: Shape,
    e: super::btcheck::BtEnv,
    c0: super::btsim::Bm,
    mem: super::btsim::BMem,
    i: nat,
    c: super::btsim::Bm,
)
    requires
        super::btcheck::cert_bt(ws, is, fs, sh),
        super::btcheck::entry_bt(c0.m, e),
        super::btsim::exec_b(is, c0, mem, i) == Some(c),
        e.len == mem.subj.len(),
        sh.x12,
        !fs[c.m.pc].fresh8,
    ensures
        x12_runs(is, mem, c),
{
    assert forall|j: nat| #[trigger] super::btsim::exec_b(is, c, mem, j) is Some implies super::btsim::exec_b(
        is,
        c,
        mem,
        j,
    )->0.m.x[12] == mem.subj.len() by {
        super::btrun::lemma_exec_b_split(is, c0, mem, i, j);
        let d = super::btsim::exec_b(is, c, mem, j)->0;
        let n = i + j;
        assert(super::btsim::exec_b(is, c0, mem, n) == Some(d));
        super::btrun::lemma_exec_run(is, c0, mem, i, n);
        super::btrun::lemma_exec_run(is, c0, mem, n, n);
        let vs = super::btrun::loads_b(is, c0, mem, n);
        lemma_nf8_steps(ws, is, fs, sh, e, c0.m, vs, i, n);
        super::btcheck::lemma_cert_bt_safe(ws, is, fs, sh, e, c0.m, vs, n);
    }
}

// ---- The layout ----

/// [`scs_adm`] but for the backtrack routine's place: what
/// `btvalidate::layout_base` gives a layout with the flag, before the
/// places are laid out. Opaque, as [`scs_adm`].
#[verifier::opaque]
pub(crate) open spec fn scs_adm0(p: Program<u8>, l: BtLay) -> bool {
    let n = p.insts@.len() as int;
    &&& crate::vm::spec_scs::scs_prog(p)
    &&& forall|k: int| 0 <= k < n ==> #[trigger] scs_inst(p, k)
    &&& l.napl
    &&& l.skip.len() == 0
}

/// [`scs_adm0`] reads only the program, BT-napl's flag, the bail class
/// and the skip.
pub(crate) proof fn lemma_scs_adm0_same(p: Program<u8>, a: BtLay, b: BtLay)
    requires
        scs_adm0(p, a),
        a.napl == b.napl,
        a.bail == b.bail,
        a.skip == b.skip,
    ensures
        scs_adm0(p, b),
{
    reveal(scs_adm0);
}

/// [`scs_adm`] from [`scs_adm0`] and the backtrack routine laid out after
/// the last template.
pub(crate) proof fn lemma_scs_adm_of(p: Program<u8>, l: BtLay)
    requires
        scs_adm0(p, l),
        l.back == l.heads[p.insts@.len() - 1] + super::btsim::tmpl(p, l, p.insts@.len() - 1).len(),
    ensures
        scs_adm(p, l),
{
    reveal(scs_adm0);
    reveal(scs_adm);
}

/// A `spec_scs::scs_prog` program has a non-atomic lookaround
/// (`spec_napl::na_inst`), so it is laid out with verbs and no skip, and
/// it is no `spec_nl::plain_nl` program.
pub(crate) proof fn lemma_scs_na<U>(p: Program<U>)
    requires
        crate::vm::spec_scs::scs_prog(p),
    ensures
        !crate::vm::spec_napl::no_na(p),
        !crate::vm::spec_nl::plain_nl(p),
{
    reveal(crate::vm::spec_scs::scs_prog);
    let k = choose|k: int| 0 <= k < p.insts@.len() && #[trigger] crate::vm::spec_scs::scs_at(p, k);
    assert(crate::vm::spec_napl::na_inst(p.insts@[k]));
}

/// BT-napl's flag at an atomic group's end or a non-atomic lookaround
/// (`spec_napl::look_n_at`) is a `spec_napl::napl_prog` program's: a
/// layout with this module's flag has neither ([`scs_adm`]), so its
/// flag is BT-napl's own (`btsim::bt_code_u`).
pub(crate) proof fn lemma_napl_of(is: Seq<Insn>, p: Program<u8>, l: BtLay, k: int)
    requires
        super::btsim::bt_code(is, p, l),
        l.napl,
        0 <= k < p.insts@.len(),
        p.insts@[k] is AtomicEnd || crate::vm::spec_napl::look_n_at(p, k),
    ensures
        crate::vm::spec_napl::napl_prog(p),
{
    if l.scs {
        reveal(scs_adm);
        assert(scs_inst(p, k));
        crate::vm::spec_scs::lemma_scs_prog(p);
        assert(!crate::vm::spec_napl::look_n_at(p, k));
    }
}

/// A layout with BT-napl's flag has no variable-length lookbehind
/// (`spec_vlb::no_vlb`): `spec_napl::napl_prog`'s, or with this module's
/// flag `spec_scs::scs_prog`'s.
pub(crate) proof fn lemma_napl_vlb(is: Seq<Insn>, p: Program<u8>, l: BtLay)
    requires
        super::btsim::bt_code(is, p, l),
        l.napl,
    ensures
        crate::vm::spec_vlb::no_vlb(p),
{
    if l.scs {
        reveal(scs_adm);
        crate::vm::spec_scs::lemma_scs_prog(p);
        assert forall|k: int| 0 <= k < p.insts@.len() implies !#[trigger] crate::vm::spec_vlb::look_v_at(p, k) by {
            assert(!crate::vm::spec_napl::look_n_at(p, k) && !crate::vm::spec_vlb::look_v_at(p, k));
        }
    } else {
        crate::vm::spec_napl::lemma_napl_prog(p);
    }
}

/// A layout with this module's flag has no `(*ACCEPT)`
/// (`spec_scs::scs_prog`).
pub(crate) proof fn lemma_scs_no_accept(is: Seq<Insn>, p: Program<u8>, l: BtLay, k: int)
    requires
        super::btsim::bt_code(is, p, l),
        l.scs,
    ensures
        !crate::vm::spec::accept_at(p, k),
{
    reveal(scs_adm);
    crate::vm::spec_scs::lemma_scs_prog(p);
}

/// The program of code with the flag ([`scs_adm`]) is no
/// `spec_nl::plain_nl` one, in either mode: its answers are
/// `btcall::verb_searched`'s, which the C side's premise on `NOTEOL`
/// (`btcall::scs_call`) guards.
pub(crate) proof fn lemma_scs_not_plain(is: Seq<Insn>, p: Program<u8>, l: BtLay)
    requires
        super::btsim::bt_code(is, super::btsim::nonutf(p), l),
        l.scs,
    ensures
        !crate::vm::spec_nl::plain_nl(p),
{
    let q = super::btsim::nonutf(p);
    reveal(scs_adm);
    lemma_scs_na(q);
    assert(q.insts == p.insts);
    if crate::vm::spec_nl::plain_nl(p) {
        assert forall|k: int| 0 <= k < q.insts@.len() implies !#[trigger] crate::vm::spec_napl::na_inst(q.insts@[k]) by {
            assert(q.insts@[k] == p.insts@[k]);
            assert(!crate::vm::spec_napl::na_inst(p.insts@[k]));
        }
    }
}

/// The restore site ([`rsite`]): the next site, the program's first
/// `Match` with no site, laid just before btnapl's closed site
/// (`btnapl::closed_site`), so that it is `c0 - 2`. False with no such
/// `Match` or no site left. The layout checks the rest
/// ([`rsite_ok`], through `btsim::inst_ok`).
pub(crate) fn restore_site(p: &Program<u8>, site: &mut Vec<u32>, sitek: &mut Vec<usize>) -> (r: bool)
    requires
        old(site)@.len() == p.insts@.len(),
        p.insts@.len() <= 4096,
        old(sitek)@.len() <= 1023,
        forall|k: int| 0 <= k < p.insts@.len() ==> #[trigger] old(site)@[k] == u32::MAX || old(site)@[k] < 1023,
        super::btvalidate::sites_agree(old(site)@, old(sitek)@, p.insts@.len() as int),
        super::btvalidate::marks_order(*p, old(sitek)@, old(sitek)@.len() as int, old(sitek)@.len() as int),
        forall|s: int|
            0 <= s < old(sitek)@.len() ==> !(p.insts@[#[trigger] old(sitek)@[s] as int] is Recurse) && !(
            p.insts@[old(sitek)@[s] as int] is GroupEnd),
    ensures
        final(site)@.len() == p.insts@.len(),
        final(sitek)@.len() <= 1023,
        forall|k: int| 0 <= k < p.insts@.len() ==> #[trigger] final(site)@[k] == u32::MAX || final(site)@[k] < 1023,
        super::btvalidate::sites_agree(final(site)@, final(sitek)@, p.insts@.len() as int),
        super::btvalidate::marks_order(*p, final(sitek)@, final(sitek)@.len() as int, final(sitek)@.len() as int),
        forall|s: int|
            0 <= s < final(sitek)@.len() ==> !(p.insts@[#[trigger] final(sitek)@[s] as int] is Recurse) && !(
            p.insts@[final(sitek)@[s] as int] is GroupEnd),
{
    let n = p.insts.len();
    let mut k = 0;
    while k < n
        invariant
            n == p.insts@.len(),
            k <= n,
            site@ == old(site)@,
            sitek@ == old(sitek)@,
            site@.len() == n,
            sitek@.len() <= 1023,
            forall|q: int| 0 <= q < n ==> #[trigger] site@[q] == u32::MAX || site@[q] < 1023,
            super::btvalidate::sites_agree(site@, sitek@, n as int),
            super::btvalidate::marks_order(*p, sitek@, sitek@.len() as int, sitek@.len() as int),
            forall|s: int|
                0 <= s < sitek@.len() ==> !(p.insts@[#[trigger] sitek@[s] as int] is Recurse) && !(
                p.insts@[sitek@[s] as int] is GroupEnd),
        decreases n - k,
    {
        if matches!(p.insts[k], Inst::Match) && site[k] == u32::MAX {
            if sitek.len() >= 255 {
                return false;
            }
            let s = sitek.len() as u32;
            let ghost site0 = site@;
            let ghost sitek0 = sitek@;
            site.set(k, s);
            sitek.push(k);
            proof {
                assert(sitek@ == sitek0.push(k));
                assert forall|t: int| 0 <= t < sitek@.len() implies (#[trigger] sitek@[t] as int) < n && site@[sitek@[t] as int]
                    == t as u32 by {
                    if t < sitek0.len() {
                        assert(sitek@[t] == sitek0[t]);
                        assert(sitek0[t] as int != k as int);
                    }
                }
                assert forall|q: int| 0 <= q < n implies #[trigger] site@[q] == u32::MAX || ((site@[q] as int) < sitek@.len()
                    && sitek@[site@[q] as int] == q as usize) by {
                    if q != k as int {
                        assert(site@[q] == site0[q]);
                    }
                }
                assert forall|q: int| 0 <= q < n implies #[trigger] site@[q] == u32::MAX || site@[q] < 1023 by {
                    if q != k as int {
                        assert(site@[q] == site0[q]);
                    }
                }
                assert forall|t: int| 0 <= t < sitek@.len() implies ((t >= sitek@.len()) == (
                p.insts@[#[trigger] sitek@[t] as int] is AtomicStart || p.insts@[sitek@[t] as int] is LookStart)) && ((t
                    >= sitek@.len()) == (p.insts@[sitek@[t] as int] is LookStart)) by {
                    if t < sitek0.len() {
                        assert(sitek@[t] == sitek0[t]);
                    }
                }
                assert forall|t: int| 0 <= t < sitek@.len() implies !(p.insts@[#[trigger] sitek@[t] as int] is Recurse) && !(
                p.insts@[sitek@[t] as int] is GroupEnd) by {
                    if t < sitek0.len() {
                        assert(sitek@[t] == sitek0[t]);
                    }
                }
            }
            return true;
        }
        k += 1;
    }
    false
}

} // verus!

#[cfg(test)]
mod tests {
    use super::super::btcheck::{Shape, check_bt, refused_at};
    use super::super::op::Ops;
    use super::{scs_guard_b, scs_x, x12_stub_b};
    use crate::options::{CASELESS, CompileOptions, MULTILINE, UTF};
    use crate::vm::prog::{Inst, Program};

    fn prog(pat: &str, o: u32) -> Program<u8> {
        let re = crate::Regex::<u8>::new(pat.as_bytes(), &CompileOptions::with_options(o)).unwrap();
        re.program().vm().unwrap().as_program().clone()
    }

    /// The admission's computed test ([`scs_x`]): a scan_substring over
    /// the templates that keep x1 is admitted, a case-sensitive
    /// backreference (#2097), a one-step lookbehind (#2108) and an unnamed
    /// `(*COMMIT)`, `(*PRUNE)` or `(*SKIP)` (#2122) and a positive group
    /// lookaround (#2108 item 2) among them; a caseless backreference, a
    /// reference to a duplicated name, a negative group lookaround or
    /// another lookaround, another verb or no scan_substring at all is
    /// not. In UTF mode (BT-scs-u route, #2380) a verb other than an
    /// unnamed `(*COMMIT)`, `(*PRUNE)` or `(*SKIP)` (BT-look-verb-u, #2426)
    /// is not admitted (`spec_scs::scs_u`); positive group lookbehinds are
    /// since BT-scs-lbg-u (#2396).
    #[test]
    fn admits_the_first_cut() {
        for pat in [
            "(a)(*scs:(1)a)",
            "(a)(*scs:(1)a+b)",
            "(a)(b)(*scs:(1,2)[ab]*)x",
            "(a)(*scs:(1)a|b)",
            // A one-step lookahead (#2047).
            "(a)(*scs:(1)(?=a))",
            "(a)(*scs:(1)(?!b)a)",
            // A case-sensitive backreference (#2097).
            "(a)(*scs:(1)\\1)",
            // A one-step lookbehind (#2108).
            "(a)(*scs:(1)(?<=a))",
            "(a)(*scs:(1)a(?<!b))",
            // `(*COMMIT)`, `(*PRUNE)` and `(*SKIP)`, in a body or beside
            // it (#2122).
            "(a)(*scs:(1)a(*SKIP)b)",
            "(a)(*scs:(1)a(*PRUNE)b|a)",
            "(a)(*COMMIT)(*scs:(1)a)",
            // A positive group lookaround, in a body or around one
            // (#2108 item 2).
            "(a)(*scs:(1)(?=(a)))",
            "(a)(?<=(*scs:(1)a))",
        ] {
            assert!(scs_x(&prog(pat, 0)), "{pat} refused");
        }
        for pat in [
            "(a)(*scs:(1)a)",
            "(a+)(*scs:(1)a\\b)",
            "(a)(*scs:(1)(?=(a)))",
            "(a)(*scs:(1)(?<=a))",
            // A positive group lookbehind (BT-scs-lbg-u, #2396).
            "(a)(?<=(*scs:(1)a))",
            "(a)(*scs:(1)(?<=(a)))",
            // Unnamed `(*COMMIT)`, `(*PRUNE)` and `(*SKIP)`
            // (`spec_scs::verbs_cps_only`, BT-look-verb-u, #2426).
            "(a)(*scs:(1)a(*SKIP)b)",
            "(a)(*COMMIT)(*scs:(1)a)",
        ] {
            assert!(scs_x(&prog(pat, UTF)), "{pat} refused in UTF mode");
        }
        for (pat, o) in [
            ("(a)(*scs:(1)\\1)", CASELESS),
            // A one-step lookbehind with the wide guard
            // (`btlookn::look1_wide`, #2108's "stays out").
            ("(ab)(*scs:(1)(?<=\\xe9\\xe9)a)", 0),
            // A negative group lookaround (#2108 item 2).
            ("(a)(*scs:(1)(?!(a)b))", 0),
            ("(a)(?<!(*scs:(1)a))", 0),
            // A named verb, a mark and `(*THEN)` (#2122).
            ("(a)(*scs:(1)a(*SKIP:n)b)", 0),
            ("(a)(*scs:(1)a(*MARK:n)b)", 0),
            ("(a)(*scs:(1)a(*THEN)b|a)", 0),
            // In UTF mode, a verb other than an unnamed `(*COMMIT)`,
            // `(*PRUNE)` or `(*SKIP)` (`spec_scs::scs_u`, #2380, #2426).
            ("(a)(*scs:(1)a(*SKIP:n)b)", UTF),
            ("(a)(*scs:(1)a(*MARK:n)b)", UTF),
            ("(a)(*scs:(1)a(*THEN)b|a)", UTF),
            ("(a)a", 0),
        ] {
            assert!(!scs_x(&prog(pat, o)), "{pat} admitted");
        }
        // A reference to a duplicated name (a `BackrefList`, which
        // `btref::lemma_body_reflist` takes only outside such a layout),
        // in the body and after it, stays on the VM (#2097).
        for pat in [
            "(?J)(?<n>a)(?<n>b)(*scs:(1)\\k<n>)",
            "(?J)(?<n>a)(?<n>b)(*scs:(1)a)\\k<n>",
        ] {
            let p = prog(pat, 0);
            assert!(
                p.insts
                    .iter()
                    .any(|i| matches!(i, Inst::BackrefList { .. })),
                "{pat}: no BackrefList"
            );
            assert!(!scs_x(&p), "{pat} admitted");
        }
    }

    /// The admission's programs get code (`vm::bt::bt_covered`, then
    /// `btemit::emit`), laid out with the flag, BT-napl's flag and the
    /// x12 shape.
    #[test]
    fn emits_the_first_cut() {
        for pat in [
            "(a)(*scs:(1)a)",
            "(a)(*scs:(1)a+b)",
            "(a+)(*scs:(1)a)b",
            "(a)(b)(*scs:(1,2)[ab]*)x",
            // Conditions and counted groups (#2047).
            "([a-z]++)##(*scs:(1)(abc))??(?(2)!|:)",
            "([a-z]++)##(*scs:(1)(abc)|xyz){8}(?(2)!|:)",
        ] {
            let p = prog(pat, 0);
            let ctx = crate::vm::bt::bt_covered(&p).unwrap_or_else(|| panic!("{pat}: not covered"));
            let (code, l, _, _) =
                super::super::btemit::emit(&p, ctx).unwrap_or_else(|| panic!("{pat}: no code"));
            assert!(
                l.scs && l.napl && code.shape.x12,
                "{pat}: not laid out narrowing the view"
            );
            assert!(
                check_bt(&code.words, code.shape),
                "{pat}: refused at {:?}",
                refused_at(&code.words, code.shape)
            );
            // A code mutant: the entry's copy `mov x12, x1` dropped (a
            // `b .+4` in its place) is refused (`btcheck::x12_ok`).
            let at = code
                .words
                .iter()
                .position(|&w| w == 0xAA01_03EC)
                .unwrap_or_else(|| panic!("{pat}: no copy"));
            let mut m = code.words.clone();
            m[at] = 0x1400_0001;
            assert!(
                !check_bt(&m, code.shape),
                "{pat}: accepted without the copy"
            );
        }
    }

    /// Conditions on the capture state and counted groups beside and in a
    /// scan_substring's body (#2047) get code that narrows the view, which
    /// the checker certifies; with any one reached frame push's bound
    /// branch dropped (a `b .+4` in place of the `b.hi` after `cmp x16,
    /// x7`), the code is refused.
    #[test]
    fn emits_conds() {
        // Each program with its count of reached pushes.
        for (pat, want) in [
            ("([a-z]++)##(*scs:(1)(abc))??(?(2)!|:)", 8),
            ("([a-z]++)##(*scs:(1)(abc)|xyz){8}(?(2)!|:)", 9),
            ("(\\w+)(*scs:(1)(a)?(?(2)b|c)\\w)", 10),
            ("(\\w+)(*scs:(1)(?:a|bc){2,3}x)", 11),
            ("(\\w+);(?:(*scs:(1)(a)|b)){1,3}?(?(2)y|n)", 9),
            ("(?J)(?<n>a)?(\\w+)(*scs:(2)(?<n>b)?\\w)(?(<n>)!|:)", 11),
        ] {
            let p = prog(pat, 0);
            let ctx = crate::vm::bt::bt_covered(&p).unwrap_or_else(|| panic!("{pat}: not covered"));
            let (code, l, _, _) =
                super::super::btemit::emit(&p, ctx).unwrap_or_else(|| panic!("{pat}: no code"));
            assert!(
                l.scs && l.napl && code.shape.x12,
                "{pat}: not laid out narrowing the view"
            );
            assert!(
                check_bt(&code.words, code.shape),
                "{pat}: refused at {:?}",
                refused_at(&code.words, code.shape)
            );
            let live = reached(&code.words);
            let mut n = 0;
            for at in 0..code.words.len().saturating_sub(1) {
                if code.words[at] != 0xEB07_021F || !live[at] {
                    continue;
                }
                let mut m = code.words.clone();
                m[at + 1] = 0x1400_0001;
                assert!(
                    !check_bt(&m, code.shape),
                    "{pat}: accepted without the push's bound at {at}"
                );
                n += 1;
            }
            assert_eq!(n, want, "{pat}: mutants");
        }
    }

    /// `(*COMMIT)`, `(*PRUNE)` and `(*SKIP)` in a scan_substring's body
    /// or beside it (#2122) get code that narrows the view, which the
    /// checker certifies; with any one reached frame push's bound branch
    /// dropped (a `b .+4` in place of the `b.hi` after `cmp x16, x7`),
    /// the verb's own push among them, the code is refused.
    #[test]
    fn emits_verbs() {
        // Each program with its count of reached pushes.
        for (pat, want) in [
            ("(a)(b)(*scs:(2)(*scs:(1)a(*PRUNE)x)).+|(.+)", 16),
            ("(a)(b)(*scs:(2)(*scs:(1)a(*COMMIT)x)).+|(.+)", 16),
            ("(abc)(def)(*scs:(1)(*scs:(2)de(*SKIP)x)).+|(.+)", 16),
            ("(abc)(def)(*scs:(2)(*scs:(1)(*SKIP)x)).+|(.+)", 16),
            ("(\\w+)#(*scs:(1)a+(*SKIP)b)c", 10),
            ("(a+)(*scs:(1)a)(*PRUNE)b", 10),
        ] {
            let p = prog(pat, 0);
            let ctx = crate::vm::bt::bt_covered(&p).unwrap_or_else(|| panic!("{pat}: not covered"));
            let (code, l, _, _) =
                super::super::btemit::emit(&p, ctx).unwrap_or_else(|| panic!("{pat}: no code"));
            assert!(
                l.scs && l.napl && code.shape.x12,
                "{pat}: not laid out narrowing the view"
            );
            assert!(
                check_bt(&code.words, code.shape),
                "{pat}: refused at {:?}",
                refused_at(&code.words, code.shape)
            );
            let live = reached(&code.words);
            let mut n = 0;
            for at in 0..code.words.len().saturating_sub(1) {
                if code.words[at] != 0xEB07_021F || !live[at] {
                    continue;
                }
                let mut m = code.words.clone();
                m[at + 1] = 0x1400_0001;
                assert!(
                    !check_bt(&m, code.shape),
                    "{pat}: accepted without the push's bound at {at}"
                );
                n += 1;
            }
            assert_eq!(n, want, "{pat}: mutants");
        }
    }

    /// Positive group lookarounds in a scan_substring's program (#2108
    /// item 2), testinput2's four among them, get code that narrows the
    /// view, which the checker certifies; with any one reached frame
    /// push's bound branch dropped (a `b .+4` in place of the `b.hi`
    /// after `cmp x16, x7`), the group's mark's push among them, the code
    /// is refused.
    #[test]
    fn emits_groups() {
        // Each program with its count of reached pushes.
        for (pat, want) in [
            ("x(?|(*scs:(1)(?<=(.)))|()){8}", 10),
            ("(?<=(abc))(def)(*scs:(2)(*scs:(1)(*SKIP)x)).+|(ef.+)", 17),
            ("f(?:(*scs:(+1,+2)(?<=(.)))|()){16}", 10),
            ("()()()(?<=ab(*scs:(1,2,3))cd)xyz", 8),
            ("(\\w+)#(*scs:(1)(?=(ab|a))\\2c)", 9),
            ("(?=(a)(*scs:(1)a))\\w", 8),
        ] {
            let p = prog(pat, 0);
            let ctx = crate::vm::bt::bt_covered(&p).unwrap_or_else(|| panic!("{pat}: not covered"));
            let (code, l, _, _) =
                super::super::btemit::emit(&p, ctx).unwrap_or_else(|| panic!("{pat}: no code"));
            assert!(
                l.scs && l.napl && code.shape.x12,
                "{pat}: not laid out narrowing the view"
            );
            assert!(
                check_bt(&code.words, code.shape),
                "{pat}: refused at {:?}",
                refused_at(&code.words, code.shape)
            );
            let live = reached(&code.words);
            let mut n = 0;
            for at in 0..code.words.len().saturating_sub(1) {
                if code.words[at] != 0xEB07_021F || !live[at] {
                    continue;
                }
                let mut m = code.words.clone();
                m[at + 1] = 0x1400_0001;
                assert!(
                    !check_bt(&m, code.shape),
                    "{pat}: accepted without the push's bound at {at}"
                );
                n += 1;
            }
            assert_eq!(n, want, "{pat}: mutants");
        }
    }

    /// One-step lookaheads in a scan_substring's body (#2047), and beside
    /// it (after its restore and before the `(*scs:`), get code that
    /// narrows the view, which the checker certifies; with any one
    /// reached cursor bound's branch dropped (a `b .+4` in place of the
    /// `b.hs` after `cmp x15, x1`, the lookahead's unit test against the
    /// view's end: the cut end in the body, the attempt's end beside
    /// it), the code is refused.
    #[test]
    fn emits_look1() {
        // Each program with its count of reached cursor bounds.
        for (pat, want) in [
            ("()(\\w++)=(*scs:(2)(?=abc))(\\w++)", 3),
            ("(a)(*scs:(1)(?=ab))b", 2),
            ("(a)(*scs:(1)(?!ab))b", 2),
            ("(a+)(*scs:(1)(?=a)a(?!a))", 2),
            ("(a)(*scs:(1)a)(?=bc)", 2),
            ("(?=a)(a)(*scs:(1)a)b", 1),
        ] {
            let p = prog(pat, 0);
            let ctx = crate::vm::bt::bt_covered(&p).unwrap_or_else(|| panic!("{pat}: not covered"));
            let (code, l, _, _) =
                super::super::btemit::emit(&p, ctx).unwrap_or_else(|| panic!("{pat}: no code"));
            assert!(
                l.scs && l.napl && code.shape.x12,
                "{pat}: not laid out narrowing the view"
            );
            assert!(
                check_bt(&code.words, code.shape),
                "{pat}: refused at {:?}",
                refused_at(&code.words, code.shape)
            );
            let live = reached(&code.words);
            let mut n = 0;
            for at in 0..code.words.len().saturating_sub(1) {
                if code.words[at] != 0xEB01_01FF || !live[at] {
                    continue;
                }
                let mut m = code.words.clone();
                m[at + 1] = 0x1400_0001;
                assert!(
                    !check_bt(&m, code.shape),
                    "{pat}: accepted without the cursor's bound at {at}"
                );
                n += 1;
            }
            assert_eq!(n, want, "{pat}: mutants");
        }
    }

    /// One-step lookbehinds in a scan_substring's body (#2108), and beside
    /// it, get code that narrows the view, which the checker certifies;
    /// with any one reached cursor bound's branch dropped (a `b .+4` in
    /// place of the `b.hs` after `cmp x15, x1`, the unit test against the
    /// view's end, which bounds the lookbehind's units from above and, as
    /// a wrapped cursor is above it, from below), the code is refused. The
    /// floor check's `b.hi` (after `cmp x11, x15`) is not the checker's:
    /// it decides the answer (JS3', `btlook::lemma_look_floor`), not
    /// memory safety.
    #[test]
    fn emits_behind1() {
        // Each program with its count of reached cursor bounds.
        let mut off = Vec::new();
        for (pat, want) in [
            ("[A-Z]{3}([A-Z]++)#(*scs:(1)(?<=BC)XY)#", 2),
            ("(a)(*scs:(1)(?<!b)a)", 1),
            ("\\w(\\w+)#(*scs:(1)(?<=a)b)", 1),
            ("(a)(*scs:(1)a)(?<=a)b", 1),
            ("(?<=a)(b)(*scs:(1)b)c", 1),
        ] {
            let p = prog(pat, 0);
            let ctx = crate::vm::bt::bt_covered(&p).unwrap_or_else(|| panic!("{pat}: not covered"));
            let (code, l, _, _) =
                super::super::btemit::emit(&p, ctx).unwrap_or_else(|| panic!("{pat}: no code"));
            assert!(
                l.scs && l.napl && code.shape.x12,
                "{pat}: not laid out narrowing the view"
            );
            assert!(
                check_bt(&code.words, code.shape),
                "{pat}: refused at {:?}",
                refused_at(&code.words, code.shape)
            );
            let live = reached(&code.words);
            let mut n = 0;
            for at in 0..code.words.len().saturating_sub(1) {
                if code.words[at] != 0xEB01_01FF || !live[at] {
                    continue;
                }
                let mut m = code.words.clone();
                m[at + 1] = 0x1400_0001;
                assert!(
                    !check_bt(&m, code.shape),
                    "{pat}: accepted without the cursor's bound at {at}"
                );
                n += 1;
            }
            if n != want {
                off.push(format!("{pat}: {n} mutants, not {want}"));
            }
        }
        assert!(off.is_empty(), "{off:?}");
    }

    /// Anchors and word boundaries in and around a scan_substring's body
    /// (#2047) get code that narrows the view, which the checker
    /// certifies; with any one reached subject probe's bound branch
    /// dropped (a `b .+4` in place of its `b.hs`), before the position or
    /// at it, the code is refused.
    #[test]
    fn emits_anchors() {
        // Each program with its options and its counts of mutants: those
        // refused of probes before the position and of reads at it, and
        // the probes the code does not reach.
        for (pat, o, want) in [
            ("(\\d++)(*scs:(1)\\d+\\z)(\\w+)", 0, (0, 3, 3)),
            ("(\\d++)(*scs:(1)\\d+\\Z)(\\w+)", 0, (0, 4, 3)),
            ("(\\d++)(*scs:(1)\\d+$)(\\w+)", 0, (0, 4, 3)),
            ("\\b(\\w++)(*scs:(1)^)", 0, (1, 3, 1)),
            ("(a+)(*scs:(1)\\Aa\\b)\\B", 0, (2, 6, 1)),
            ("(\\w+)(*scs:(1)\\w\\B\\w*\\b)", 0, (2, 7, 2)),
            ("(\\d+)x(*scs:(1)\\d$)", 0, (0, 4, 1)),
            ("(a\\n)(*scs:(1)a\\n^)", MULTILINE, (1, 4, 0)),
            ("x\\n(\\w+)(*scs:(1)^\\w+$)", MULTILINE, (1, 5, 2)),
            ("(\\d+\\n)(*scs:(1)\\d+$)x", 0, (0, 5, 2)),
            ("(\\d+\\n)(*scs:(1)\\d+\\Z)x", 0, (0, 5, 2)),
            ("a(\\w+)(*scs:(1)\\B\\w)", 0, (1, 5, 1)),
            ("(a+)(*scs:(1)\\Ga)", 0, (0, 2, 1)),
            ("x()y(*scs:(1)$)", 0, (0, 3, 0)),
            ("x()y(*scs:(1)\\b)", 0, (1, 4, 0)),
        ] {
            let p = prog(pat, o);
            let ctx = crate::vm::bt::bt_covered(&p).unwrap_or_else(|| panic!("{pat}: not covered"));
            let (code, l, _, _) =
                super::super::btemit::emit(&p, ctx).unwrap_or_else(|| panic!("{pat}: no code"));
            assert!(
                l.scs && l.napl && code.shape.x12,
                "{pat}: not laid out narrowing the view"
            );
            assert!(
                check_bt(&code.words, code.shape),
                "{pat}: refused at {:?}",
                refused_at(&code.words, code.shape)
            );
            // Code mutants: a probe of the unit before the position
            // (`btsim::probe_before`: `sub x15, x2, #1; cmp x15, x1; b.hs;
            // ldrb w9, [x0, x15]`) or of the unit at it (`probe_at`, and
            // every other read at the position: `cmp x2, x1; b.hs; ldrb
            // w9, [x0, x2]`) without its bound branch (a `b .+4` in place
            // of the `b.hs`) is refused, wherever the code reaches it.
            // A probe the code never reaches (a repeat's resume block
            // that no branch of this program reaches) has the dataflow's
            // top facts, so its mutant is accepted; it is counted apart.
            let live = reached(&code.words);
            let (mut before, mut here, mut dead) = (0, 0, 0);
            for at in 0..code.words.len().saturating_sub(2) {
                let w = &code.words;
                let b = w[at + 2] == 0x386F_6809 && w[at] == 0xEB01_01FF;
                let h = w[at + 2] == 0x3862_6809 && w[at] == 0xEB01_005F;
                if !(b || h) {
                    continue;
                }
                let mut m = code.words.clone();
                m[at + 1] = 0x1400_0001;
                if !live[at] {
                    dead += 1;
                    continue;
                }
                assert!(
                    !check_bt(&m, code.shape),
                    "{pat}: accepted without the bound at {at}"
                );
                before += usize::from(b);
                here += usize::from(h);
            }
            assert_eq!((before, here, dead), want, "{pat}: mutants");
        }
    }

    /// Case-sensitive backreferences in and after a scan_substring
    /// body (#2097) get code with the flag, `check_bt` certifies it, and the
    /// unit loop's cursor bound (`cmp x15, x1; b.hs`) is what JS1 needs:
    /// with its `b.hs` a `b .+4` the code is refused, wherever reached.
    /// The end's bail (`cmp x14, x1; b.hi` to the bail exit) is no memory
    /// bound: its mutant certifies, and only the proofs and the
    /// differential rows catch it. Every reference has the slots' unset
    /// tests (`btsim::ref_u`), with `PCRE2_MATCH_UNSET_BACKREF` or not.
    #[test]
    fn emits_refs() {
        let unset = crate::options::MATCH_UNSET_BACKREF;
        for (pat, o, want) in [
            (
                "([a-zA-Z]+)(*scs:(1).*?(?<ABC>[A-Z]+)(*scan_substring:('ABC').*(.)\\3))#+",
                0,
                (1, 1, 1),
            ),
            ("([a-z]{2})[a-z](*scs:(1)(.*?))\\2$", 0, (1, 1, 1)),
            ("(xyz)(abc)(*scs:(-1)abc)(*scs:(-2)\\1)", 0, (1, 1, 1)),
            (
                "^([a-z]++)#(*scs:(1)a|ab|abc|abcd|abcde|abcdef|(abcdefg))\\2",
                0,
                (1, 1, 1),
            ),
            ("(a)(a)(*scs:(1)\\2)", 0, (1, 1, 1)),
            ("(x)?(b)(*scs:(2)\\1|b)z", 0, (1, 1, 1)),
            ("(a)?(b)(*scs:(2)\\1b)", unset, (1, 1, 1)),
        ] {
            let p = prog(pat, o);
            let ctx = crate::vm::bt::bt_covered(&p).unwrap_or_else(|| panic!("{pat}: not covered"));
            let (code, l, _, _) =
                super::super::btemit::emit(&p, ctx).unwrap_or_else(|| panic!("{pat}: no code"));
            assert!(
                l.scs && code.shape.x12,
                "{pat}: not laid out narrowing the view"
            );
            assert!(
                check_bt(&code.words, code.shape),
                "{pat}: refused at {:?}",
                refused_at(&code.words, code.shape)
            );
            let live = reached(&code.words);
            let (mut bound, mut bail, mut tests) = (0, 0, 0);
            let w = &code.words;
            for at in 0..w.len().saturating_sub(3) {
                // `add x11, x15, #1; cbz x11; add x11, x14, #1; cbz x11;
                // cmp x14, x1`: the slots' unset tests.
                if w[at] == 0x9100_05EB
                    && w[at + 2] == 0x9100_05CB
                    && w.get(at + 4) == Some(&0xEB01_01DF)
                {
                    tests += 1;
                }
                // `cmp x15, x1; b.hs; ldrb w10, [x0, x2]; ldrb w11, [x0, x15]`.
                if w[at] == 0xEB01_01FF && w[at + 3] == 0x386F_680B && live[at] {
                    let mut m = w.clone();
                    m[at + 1] = 0x1400_0001;
                    assert!(
                        !check_bt(&m, code.shape),
                        "{pat}: accepted without the cursor bound at {at}"
                    );
                    bound += 1;
                }
                // `cmp x14, x1; b.hi` to the bail exit (word 4).
                if w[at] == 0xEB01_01DF && w[at + 1] & 0xFF00_001F == 0x5400_0008 && live[at] {
                    let off = ((w[at + 1] >> 5) & 0x7_FFFF) as i64;
                    let off = if off & 0x4_0000 != 0 {
                        off - 0x8_0000
                    } else {
                        off
                    };
                    if i64::try_from(at).unwrap() + 1 + off == 4 {
                        let mut m = w.clone();
                        m[at + 1] = 0x1400_0001;
                        assert!(
                            check_bt(&m, code.shape),
                            "{pat}: the end's bail is a memory bound at {at}"
                        );
                        bail += 1;
                    }
                }
            }
            assert_eq!((bound, bail, tests), want, "{pat}: mutants and unset tests");
        }
    }

    /// The words `ws`'s code reaches from its entry: every instruction
    /// falls through but `b` and `ret`, and every branch reaches its
    /// target (the profile has no indirect branch).
    fn reached(ws: &[u32]) -> Vec<bool> {
        use super::super::check::{Insn, decode_bt, target_exec};
        let is: Vec<Insn> = ws.iter().map(|&w| decode_bt(w).unwrap()).collect();
        let n = is.len();
        let mut seen = vec![false; n];
        let mut todo = vec![0];
        while let Some(pc) = todo.pop() {
            if pc >= n || seen[pc] {
                continue;
            }
            seen[pc] = true;
            let i = is[pc];
            if !matches!(i, Insn::Ret | Insn::B { .. }) {
                todo.push(pc + 1);
            }
            if matches!(
                i,
                Insn::B { .. }
                    | Insn::BCond { .. }
                    | Insn::CbX2 { .. }
                    | Insn::CbW { .. }
                    | Insn::CbX { .. }
            ) {
                todo.extend(target_exec(pc, i, n));
            }
        }
        seen
    }

    /// The entry's stub and the next start's guard of a layout that
    /// narrows the view, as `btvalidate::stub_b` emits them
    /// ([`x12_stub_b`], [`scs_guard_b`]), certify in a layout whose x12
    /// holds the length; with the copy `mov x12, x1` after the calls'
    /// load the code is refused there (`btcheck::x12_ok`).
    #[test]
    fn certifies_the_stub_and_guard() {
        let sh = Shape {
            fw: 4,
            bw: 8,
            slo: 6,
            shi: 8,
            x12: true,
        };
        let mut w = vec![
            0xD503_245F, // bti c
            0x1400_0005, // b 6
            0x5280_0000, // movz w0, #0
            0xD65F_03C0, // ret
            0x5280_0040, // BAIL: movz w0, #2
            0xD65F_03C0, // ret
        ];
        let mut o = Ops::new();
        x12_stub_b(&mut o, 6, 15);
        scs_guard_b(&mut o, 13);
        w.extend_from_slice(&o.words());
        assert_eq!(w.len(), 15);
        assert_eq!(w[6], 0xAA01_03EC, "mov x12, x1");
        assert_eq!(w[13], 0xEB01_019F, "cmp x12, x1");
        w.extend_from_slice(&[
            0x5280_0000, // movz w0, #0
            0xD65F_03C0, // ret
        ]);
        assert!(check_bt(&w, sh), "refused at {:?}", refused_at(&w, sh));
        let mut m = w.clone();
        m[6..9].rotate_left(1);
        assert!(
            !check_bt(&m, sh),
            "x12 copied after the calls' load accepted"
        );
    }
}
