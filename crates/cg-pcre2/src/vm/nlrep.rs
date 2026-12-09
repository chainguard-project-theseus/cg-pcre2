//! A repeated `\R` in the VM spec (verus/theorems/JIT-NL1.md; #1783's
//! second part).
//!
//! A greedy, lazy or bounded `\R` repeat is one `RepeatOne` over
//! `Inst::AnyNewline`. `spec::rep_local` does not admit it, and the
//! backtracking JIT's proofs (linear/native, vm/bt.rs) read `rep_local`,
//! `rep_start`, `rep_back`, `take_run` and `give_back_spec` as they are, so
//! the `\R` repeat is specified here, beside them, as vm/xrep.rs does for
//! `\X`:
//!
//! - [`nl_rep`]: the `RepeatOne` at `pc` repeats `\R`.
//! - [`take_nl`]: the run of `\R`s from a position, each to where
//!   `spec::nl_end` (VS-R) ends it. `Machine::item_run` takes it: its
//!   lone-CR stop past the minimum (#281) fires only at the subject's end,
//!   where no `\R` starts ([`lemma_nl_none_at_end`]).
//! - [`give_back_n`]: `Machine::give_back`'s rule for `\R`, one character
//!   back (`give_back_spec` of `Any`) and a CRLF as one ([`lf_after_cr`]),
//!   never below the floor; `give_back_spec` for every other item.
//! - [`nrep_start`] and [`nrep_back`]: `rep_start` and `rep_back` with
//!   them, the same for every repeat but a `\R` one ([`lemma_nrep_plain`]).
//!
//! The steps are local (LZ1's cut windows, [`lemma_nrep_start_local`],
//! [`lemma_nrep_back_local`]): a `\R` reads at most the unit after its
//! character, and the give-back only below the run's end. Every greedy
//! choice point [`nrep_start`] pushes, and every one [`nrep_back`] keeps,
//! ends on a boundary of the `\R`s from its floor ([`nl_back_ok`]), and the
//! give-back from one returns to the boundary before it
//! ([`lemma_nrep_start_frame`], [`lemma_nrep_back_frame`]), in a window
//! valid from its floor where [`nl_backs`] holds.

#[cfg(verus_keep_ghost)]
use super::cluster::{next_ok, valid_from};
#[cfg(verus_keep_ghost)]
use super::exec::{Machine, Step, xg_carry};
#[cfg(verus_keep_ghost)]
use super::prog::{Bsr, Inst, Program, RepeatMode};
#[cfg(verus_keep_ghost)]
use super::spec::{
    AttemptView, ChoiceC, Config, lemma_back_cv_rep, lemma_rep_at, moved, nl_at, rep_at,
    vm_back_cv, vm_rep_c, vm_rep_cv, vm_run_cv,
};
#[cfg(verus_keep_ghost)]
use super::spec::{
    Choice, RepNext, any_unit_spec, back_char_spec, char_at_spec, give_back_spec, lemma_ascii_read,
    lemma_back_char_local, lemma_char_at_local, lemma_char_len, lemma_nl_end_within,
    lemma_rep_back_local, lemma_rep_local_is, lemma_rep_start_local, local_item, nl_end, rep_back,
    rep_back_within, rep_choice, rep_local, rep_start, rep_start_within, rep_want,
};
#[cfg(verus_keep_ghost)]
use super::witness::lemma_back_char_le;
#[cfg(verus_keep_ghost)]
use super::xrep::{xg_rep, xrep_back, xrep_start};
#[cfg(verus_keep_ghost)]
use cg_pcre2_syntax::Width;
#[cfg(verus_keep_ghost)]
use cg_pcre2_syntax::units::{CodeUnit, bad_from, first_bad, lemma_valid_char_at};
use vstd::prelude::*;

verus! {

// ---- The repeat ----

/// The `RepeatOne` at `pc` repeats `\R`: its item, at `pc + 1`, is
/// `AnyNewline`, or (VS-nlw-rep, #2169) the wide view's mode-free
/// `NlWide`, which no program the VM runs holds (`verify` refuses it).
pub(crate) open spec fn nl_rep<U>(prog: Program<U>, pc: int) -> bool {
    &&& 0 <= pc
    &&& pc + 1 < prog.insts@.len()
    &&& pc + 2 <= usize::MAX
    &&& prog.insts@[pc] is RepeatOne
    &&& (prog.insts@[pc + 1] is AnyNewline || prog.insts@[pc + 1] is NlWide)
}

/// The mode a `\R` repeat's run reads (VS-nlw-rep): UTF mode for the
/// view's `NlWide`, as `spec::nlw_next` reads it; the program's for
/// `AnyNewline`.
pub(crate) open spec fn nl_utf<U>(prog: Program<U>, pc: int) -> bool {
    prog.utf || prog.insts@[pc + 1] is NlWide
}

/// A `\R` repeat of the VM: its item is `AnyNewline`, so it reads the
/// program's mode ([`nl_utf`] is `prog.utf`).
pub(crate) open spec fn nl_vm<U>(prog: Program<U>, pc: int) -> bool {
    nl_rep(prog, pc) && prog.insts@[pc + 1] is AnyNewline
}

/// No repeat of the view's `NlWide` (VS-nlw-rep): `spec::vm_run_c`, which
/// has no `\R` repeat arm, runs such a program as `spec::vm_run_cv` and
/// `spec::vm_run_cs` do under their other premises
/// (`spec::lemma_run_cv_c`, `spec::lemma_run_cs_c`), as `spec::no_nl`
/// says for `AnyNewline`. Every program `verify` admits has it
/// ([`lemma_specified_cg_nlw_free`]).
pub(crate) open spec fn nlw_free<U>(prog: Program<U>) -> bool {
    forall|k: int| 0 < k < prog.insts@.len() ==> !(#[trigger] prog.insts@[k] is NlWide && prog.insts@[k - 1] is RepeatOne)
}

/// The `RepeatOne` at `pc` repeats the wide view's `NlWide` (BT-R-rep-utf,
/// #1783): a [`nl_rep`] whose run is in UTF mode in either mode
/// ([`nl_utf`]), so it starts and backtracks alike in both
/// ([`lemma_nlw_rep_mode`]).
pub(crate) open spec fn nlw_rep<U>(prog: Program<U>, pc: int) -> bool {
    nl_rep(prog, pc) && prog.insts@[pc + 1] is NlWide
}

/// A repeat of `NlWide` ([`nlw_rep`]) starts and backtracks the same in
/// two programs that differ at most in their mode.
pub(crate) proof fn lemma_nlw_rep_mode<U: CodeUnit>(
    p: Program<U>,
    q: Program<U>,
    s: Seq<U>,
    pc: int,
    pos: int,
    aux: int,
    min: u32,
    max: u32,
    mode: RepeatMode,
)
    requires
        q.insts == p.insts,
        q.bsr == p.bsr,
        nlw_rep(p, pc),
    ensures
        nlw_rep(q, pc),
        nrep_start(q, s, pc, pos, min, max, mode) == nrep_start(p, s, pc, pos, min, max, mode),
        nrep_back(q, s, pc, pos, aux) == nrep_back(p, s, pc, pos, aux),
{
    assert(nl_utf(q, pc) && nl_utf(p, pc));
    assert(nl_back1(q, s, q.insts@[pc + 1], pos, aux) == nl_back1(p, s, p.insts@[pc + 1], pos, aux));
    assert(give_back_n(q, s, q.insts@[pc + 1], pos, aux) == give_back_n(p, s, p.insts@[pc + 1], pos, aux));
}

/// A `spec::specified_cg` program is [`nlw_free`]: an `NlWide` is none of
/// its kinds.
pub(crate) proof fn lemma_specified_cg_nlw_free<U>(prog: Program<U>)
    requires
        super::spec::specified_cg(prog),
    ensures
        nlw_free(prog),
{
    assert forall|k: int| 0 < k < prog.insts@.len() implies !(#[trigger] prog.insts@[k] is NlWide && prog.insts@[k - 1] is RepeatOne) by {
        super::spec::lemma_specified_cg_at(prog, k);
    }
}

/// The `\R` repeats `spec::specified_cv` admits (JIT-NL1 slice 2d): a
/// greedy or possessive one. A lazy one's backtracking
/// (`Machine::lazy_count`, `lazy_backed`, `lazy_skips`) still reads
/// `xrep_back` only (JIT-NL1, "Not yet").
pub(crate) open spec fn nl_rep_ok<U>(prog: Program<U>, pc: int) -> bool {
    &&& nl_vm(prog, pc)
    &&& !(prog.insts@[pc] matches Inst::RepeatOne { mode, .. } && mode == RepeatMode::Lazy)
}

/// A `\R` repeat is neither a local item's nor a `\X`'s: [`rep_local`]
/// and `xrep::xg_rep` stay false for it, so every proof that reads them
/// is unchanged.
pub(crate) proof fn lemma_nl_rep_not_local<U>(prog: Program<U>, pc: int)
    requires
        nl_rep(prog, pc),
    ensures
        !rep_local(prog, pc),
        !local_item(prog.insts@[pc + 1]),
        !xg_rep(prog, pc),
{
    lemma_rep_local_is(prog, pc);
}

/// No `\R` repeat fails at once: `any_unit_spec` is false for its item.
pub(crate) proof fn lemma_nl_no_quick<U: CodeUnit>(prog: Program<U>, pc: int)
    requires
        nl_rep(prog, pc),
    ensures
        !any_unit_spec(prog, prog.insts@[pc + 1]),
{
    reveal(any_unit_spec);
}

/// The run of `\R`s from `pos` of the window `s`, taken while one starts
/// and at most `want` of them: how many it took, and where the last ends
/// (`take_run`'s shape, with `nl_end` as the item's step).
#[verifier::opaque]
pub(crate) open spec fn take_nl<U: CodeUnit>(s: Seq<U>, utf: bool, bsr: Bsr, pos: int, want: nat) -> (nat, int)
    decreases want,
{
    if want == 0 {
        (0, pos)
    } else {
        match nl_end(s, utf, bsr, pos) {
            Some(e) => {
                let r = take_nl(s, utf, bsr, e, (want - 1) as nat);
                ((r.0 + 1) as nat, r.1)
            },
            None => (0, pos),
        }
    }
}

/// `b`, above the floor, is the LF of a CRLF: `Machine::give_back`'s test
/// for giving a `\R`'s CRLF back as one.
pub(crate) open spec fn lf_after_cr<U: CodeUnit>(s: Seq<U>, floor: int, b: int) -> bool {
    &&& floor < b
    &&& 1 <= b < s.len()
    &&& s[b].spec_value() == 0x0a
    &&& s[b - 1].spec_value() == 0x0d
}

/// One character back from `pos`, never below `floor`, as in UTF mode
/// (`give_back_spec`'s UTF arm, [`lemma_wide_back`]): the view's `NlWide`
/// repeat's give-back whatever the program's mode (VS-nlw-rep).
pub(crate) open spec fn wide_back<U: CodeUnit>(s: Seq<U>, pos: int, floor: int) -> Option<int> {
    if pos < 1 {
        None
    } else {
        let b = back_char_spec(s, pos - 1, floor);
        Some(
            if b < floor {
                floor
            } else {
                b
            },
        )
    }
}

/// In UTF mode `give_back_spec` of `Any` is [`wide_back`].
pub(crate) proof fn lemma_wide_back<U: CodeUnit>(prog: Program<U>, s: Seq<U>, pos: int, floor: int)
    requires
        prog.utf,
    ensures
        give_back_spec(prog, s, Inst::Any, pos, floor) == wide_back(s, pos, floor),
{
}

/// One character back from `pos` for a `\R` repeat's `item`: in UTF mode
/// for the view's `NlWide` ([`wide_back`]), in the program's mode for
/// `AnyNewline` (`give_back_spec` of `Any`).
pub(crate) open spec fn nl_back1<U: CodeUnit>(prog: Program<U>, s: Seq<U>, item: Inst, pos: int, floor: int) -> Option<int> {
    if item is NlWide {
        wide_back(s, pos, floor)
    } else {
        give_back_spec(prog, s, Inst::Any, pos, floor)
    }
}

/// [`nl_back1`] of a `\R` item in its mode: [`wide_back`] in UTF mode,
/// one unit back, never below `floor`, outside it.
pub(crate) proof fn lemma_nl_back1<U: CodeUnit>(prog: Program<U>, s: Seq<U>, item: Inst, pos: int, floor: int)
    requires
        item is AnyNewline || item is NlWide,
    ensures
        nl_back1(prog, s, item, pos, floor) == if prog.utf || item is NlWide {
            wide_back(s, pos, floor)
        } else if pos - 1 < floor {
            None
        } else {
            Some(pos - 1)
        },
{
}

/// In UTF mode the view's `NlWide` repeat gives back as `AnyNewline`'s.
pub(crate) proof fn lemma_give_back_n_wide<U: CodeUnit>(prog: Program<U>, s: Seq<U>, pos: int, floor: int)
    requires
        prog.utf,
    ensures
        give_back_n(prog, s, Inst::NlWide, pos, floor) == give_back_n(prog, s, Inst::AnyNewline, pos, floor),
{
    lemma_wide_back(prog, s, pos, floor);
}

/// Where a greedy repeat's run of `item` ending at `pos` ends with one
/// item fewer, never below `floor` (`Machine::give_back`): for `\R`, one
/// character back (`give_back_spec` of `Any`), and one more unit where
/// that lands, above the floor, on the LF of a CRLF; for every other item,
/// `give_back_spec`.
pub(crate) open spec fn give_back_n<U: CodeUnit>(prog: Program<U>, s: Seq<U>, item: Inst, pos: int, floor: int) -> Option<
    int,
> {
    if item is AnyNewline || item is NlWide {
        match nl_back1(prog, s, item, pos, floor) {
            Some(b) => Some(
                if lf_after_cr(s, floor, b) {
                    b - 1
                } else {
                    b
                },
            ),
            None => None,
        }
    } else {
        give_back_spec(prog, s, item, pos, floor)
    }
}

/// `rep_start` with `\R`: a `\R` repeat takes the run of `\R`s
/// ([`take_nl`]), fails short of `min`, and else goes on at the run's end
/// with `rep_choice`'s choice point. No `\R` repeat fails at once
/// ([`lemma_nl_no_quick`]). Every other repeat is `rep_start`'s.
pub(crate) open spec fn nrep_start<U: CodeUnit>(
    prog: Program<U>,
    s: Seq<U>,
    pc: int,
    pos: int,
    min: u32,
    max: u32,
    mode: RepeatMode,
) -> RepNext {
    if !nl_rep(prog, pc) {
        rep_start(prog, s, pc, pos, min, max, mode)
    } else {
        let r = take_nl(s, nl_utf(prog, pc), prog.bsr, pos, rep_want(min, max, mode));
        if r.0 < min {
            RepNext::Fail
        } else {
            RepNext::Go(r.1, rep_choice(pc, r.1, take_nl(s, nl_utf(prog, pc), prog.bsr, pos, min as nat).1, min, max, mode))
        }
    }
}

/// `rep_back` with `\R`: a greedy `\R` repeat gives back one `\R`
/// ([`give_back_n`]), keeping the choice point while above its floor
/// `aux`; a lazy one takes one more, failing on where none starts, keeping
/// the choice point while `aux - 1` counts are left. Every other repeat is
/// `rep_back`'s.
pub(crate) open spec fn nrep_back<U: CodeUnit>(prog: Program<U>, s: Seq<U>, pc: int, pos: int, aux: int) -> RepNext {
    if !nl_rep(prog, pc) {
        rep_back(prog, s, pc, pos, aux)
    } else {
        match prog.insts@[pc] {
            Inst::RepeatOne { mode, .. } => match mode {
                RepeatMode::Greedy => if pos <= aux {
                    RepNext::Stuck
                } else {
                    match give_back_n(prog, s, prog.insts@[pc + 1], pos, aux) {
                        Some(b) => RepNext::Go(
                            b,
                            if b > aux {
                                Some(Choice::Rep(pc, b, aux))
                            } else {
                                None
                            },
                        ),
                        None => RepNext::Stuck,
                    }
                },
                RepeatMode::Lazy => match nl_end(s, nl_utf(prog, pc), prog.bsr, pos) {
                    None => RepNext::Fail,
                    Some(e) => if aux < 1 {
                        RepNext::Stuck
                    } else {
                        let more = if aux == usize::MAX {
                            aux
                        } else {
                            aux - 1
                        };
                        RepNext::Go(
                            e,
                            if more > 0 {
                                Some(Choice::Rep(pc, e, more))
                            } else {
                                None
                            },
                        )
                    },
                },
                RepeatMode::Possessive => RepNext::Stuck,
            },
            _ => RepNext::Stuck,
        }
    }
}

/// The step `spec::vm_run_cv` takes at a `RepeatOne` in a window with
/// floor `wf` (JIT-NL1 slice 2d): [`nrep_start`] for a `\R` repeat,
/// `xrep::xrep_start` (which is `rep_start` for a local item's) for every
/// other.
pub(crate) open spec fn cv_start<U: CodeUnit>(
    prog: Program<U>,
    s: Seq<U>,
    wf: int,
    pc: int,
    pos: int,
    min: u32,
    max: u32,
    mode: RepeatMode,
) -> RepNext {
    if nl_rep(prog, pc) {
        nrep_start(prog, s, pc, pos, min, max, mode)
    } else {
        xrep_start(prog, s, wf, pc, pos, min, max, mode)
    }
}

/// The step `spec::vm_back_cv` takes onto a repeat's choice point
/// `Rep(pc, pos, aux)` in a window with floor `wf` (JIT-NL1 slice 2d):
/// [`nrep_back`] for a `\R` repeat, `xrep::xrep_back` (which is `rep_back`
/// for a local item's) for every other.
pub(crate) open spec fn cv_back<U: CodeUnit>(prog: Program<U>, s: Seq<U>, wf: int, pc: int, pos: int, aux: int) -> RepNext {
    if nl_rep(prog, pc) {
        nrep_back(prog, s, pc, pos, aux)
    } else {
        xrep_back(prog, s, wf, pc, pos, aux)
    }
}

/// What a repeat's step at `pos` reads stays within `f`: `rep_start_within`
/// for every repeat but a `\R` one, whose run ends below `f`, or by `f`
/// when it took every count it wanted.
pub(crate) open spec fn nrep_start_within<U: CodeUnit>(
    prog: Program<U>,
    s: Seq<U>,
    pc: int,
    pos: int,
    min: u32,
    max: u32,
    mode: RepeatMode,
    f: int,
) -> bool {
    if nl_rep(prog, pc) {
        let r = take_nl(s, nl_utf(prog, pc), prog.bsr, pos, rep_want(min, max, mode));
        r.1 < f || (r.0 == rep_want(min, max, mode) && r.1 <= f)
    } else {
        rep_start_within(prog, s, pc, pos, min, max, mode, f)
    }
}

/// What backtracking onto `Rep(pc, pos, _)` reads stays within `f`:
/// `rep_back_within` for every repeat but a `\R` one, whose lazy next `\R`,
/// if one starts, ends by `f`. (A greedy one reads only below `pos`.)
pub(crate) open spec fn nrep_back_within<U: CodeUnit>(prog: Program<U>, s: Seq<U>, pc: int, pos: int, f: int) -> bool {
    if nl_rep(prog, pc) {
        (prog.insts@[pc] matches Inst::RepeatOne { mode, .. } && mode == RepeatMode::Lazy) ==> (nl_end(
            s,
            nl_utf(prog, pc),
            prog.bsr,
            pos,
        ) matches Some(e) ==> e <= f)
    } else {
        rep_back_within(prog, s, pc, pos, f)
    }
}

/// VS-nlw (#2132): a repeat at `pc` is a `\R` one, starts and backtracks
/// the same in two programs with the same mode and `\R` convention that
/// hold the same repeat there and, where either repeats a `\R`, the same
/// item (the wide view's run lemmas, `spec_wview::lemma_wview_run_cv`).
pub(crate) proof fn lemma_nrep_same<U: CodeUnit>(
    p: Program<U>,
    q: Program<U>,
    s: Seq<U>,
    pc: int,
    pos: int,
    aux: int,
    min: u32,
    max: u32,
    mode: RepeatMode,
)
    requires
        q.insts@.len() == p.insts@.len(),
        q.utf == p.utf,
        q.bsr == p.bsr,
        0 <= pc < p.insts@.len() ==> q.insts@[pc] == p.insts@[pc],
        nl_rep(p, pc) || nl_rep(q, pc) ==> q.insts@[pc + 1] == p.insts@[pc + 1],
    ensures
        nl_rep(q, pc) == nl_rep(p, pc),
        nl_rep(p, pc) ==> nrep_start(q, s, pc, pos, min, max, mode) == nrep_start(p, s, pc, pos, min, max, mode),
        nl_rep(p, pc) ==> nrep_back(q, s, pc, pos, aux) == nrep_back(p, s, pc, pos, aux),
{
    if nl_rep(p, pc) {
        assert(give_back_n(q, s, q.insts@[pc + 1], pos, aux) == give_back_n(p, s, p.insts@[pc + 1], pos, aux));
    }
}

/// VS-nlw-rep (#2169): the wide view `w` of a UTF program `p` that holds
/// the item of `p`'s `\R` repeat at `pc` as `NlWide` starts, backtracks
/// and gives back there as `p` does, and reads the same, whatever `w`'s
/// own mode: `NlWide`'s run is in UTF mode ([`nl_utf`]), as `p`'s is, and
/// its give-back [`wide_back`] is `p`'s one character back
/// ([`lemma_wide_back`]). For the wide view's run lemmas (`spec_wview`,
/// BT-R-rep-utf), where `lemma_nrep_same` asks the same item.
pub(crate) proof fn lemma_nrep_wide<U: CodeUnit>(
    p: Program<U>,
    w: Program<U>,
    s: Seq<U>,
    pc: int,
    pos: int,
    aux: int,
    min: u32,
    max: u32,
    mode: RepeatMode,
    f: int,
)
    requires
        p.utf,
        w.bsr == p.bsr,
        w.insts@.len() == p.insts@.len(),
        nl_rep(p, pc),
        w.insts@[pc] == p.insts@[pc],
        w.insts@[pc + 1] is NlWide,
    ensures
        nl_rep(w, pc),
        nl_utf(w, pc) && nl_utf(p, pc),
        give_back_n(w, s, w.insts@[pc + 1], pos, aux) == give_back_n(p, s, p.insts@[pc + 1], pos, aux),
        nrep_start(w, s, pc, pos, min, max, mode) == nrep_start(p, s, pc, pos, min, max, mode),
        nrep_back(w, s, pc, pos, aux) == nrep_back(p, s, pc, pos, aux),
        nrep_start_within(w, s, pc, pos, min, max, mode, f) == nrep_start_within(p, s, pc, pos, min, max, mode, f),
        nrep_back_within(w, s, pc, pos, f) == nrep_back_within(p, s, pc, pos, f),
{
    lemma_wide_back(p, s, pos, aux);
    assert(nl_back1(w, s, w.insts@[pc + 1], pos, aux) == nl_back1(p, s, p.insts@[pc + 1], pos, aux));
    assert(give_back_n(w, s, w.insts@[pc + 1], pos, aux) == give_back_n(p, s, p.insts@[pc + 1], pos, aux));
}

// ---- The run of `\R`s ----

/// No `\R` starts at the window's end: `Machine::item_run`'s stop after a
/// lone CR that ends the subject, past the minimum, ends the run where
/// [`take_nl`] does.
pub(crate) proof fn lemma_nl_none_at_end<U: CodeUnit>(s: Seq<U>, utf: bool, bsr: Bsr)
    ensures
        nl_end(s, utf, bsr, s.len() as int) is None,
{
    reveal(char_at_spec);
}

/// A run's count is at most what it wanted; it ends at or past where it
/// started, past it and within the window when it took any.
pub(crate) proof fn lemma_take_nl_bounds<U: CodeUnit>(s: Seq<U>, utf: bool, bsr: Bsr, pos: int, want: nat)
    ensures
        take_nl(s, utf, bsr, pos, want).0 <= want,
        pos <= take_nl(s, utf, bsr, pos, want).1,
        take_nl(s, utf, bsr, pos, want).0 == 0 ==> take_nl(s, utf, bsr, pos, want).1 == pos,
        take_nl(s, utf, bsr, pos, want).0 > 0 ==> pos < take_nl(s, utf, bsr, pos, want).1 <= s.len(),
    decreases want,
{
    reveal_with_fuel(take_nl, 2);
    if want > 0 {
        if let Some(e) = nl_end(s, utf, bsr, pos) {
            lemma_nl_end_within(s, utf, bsr, pos);
            lemma_take_nl_bounds(s, utf, bsr, e, (want - 1) as nat);
        }
    }
}

/// Each `\R` of a run takes at least one unit (JIT-NL1 slice 2d, what the
/// witness bridge's `run_move` needs of a run).
pub(crate) proof fn lemma_take_nl_width<U: CodeUnit>(s: Seq<U>, utf: bool, bsr: Bsr, pos: int, want: nat)
    ensures
        take_nl(s, utf, bsr, pos, want).1 - pos >= take_nl(s, utf, bsr, pos, want).0,
        take_nl(s, utf, bsr, pos, want).1 <= s.len() || take_nl(s, utf, bsr, pos, want).1 == pos,
    decreases want,
{
    reveal_with_fuel(take_nl, 2);
    if want > 0 {
        if let Some(e) = nl_end(s, utf, bsr, pos) {
            lemma_nl_end_within(s, utf, bsr, pos);
            lemma_take_nl_width(s, utf, bsr, e, (want - 1) as nat);
            lemma_take_nl_bounds(s, utf, bsr, e, (want - 1) as nat);
        }
    }
}

/// A greedy `\R` repeat's give-back from above its floor stays between
/// the floor and the run's end (JIT-NL1 slice 2d, for the witness bridge).
pub(crate) proof fn lemma_give_back_n_bounds<U: CodeUnit>(prog: Program<U>, s: Seq<U>, item: Inst, pos: int, floor: int)
    requires
        item is AnyNewline || item is NlWide,
        0 <= floor < pos,
        give_back_n(prog, s, item, pos, floor) is Some,
    ensures
        floor <= give_back_n(prog, s, item, pos, floor)->0 < pos,
{
    lemma_nl_back1(prog, s, item, pos, floor);
    if prog.utf || item is NlWide {
        lemma_back_char_le(s, pos - 1, floor);
    }
}

/// A shorter run is a prefix of a longer one: wanting `m <= want` takes
/// `m` `\R`s ending by the longer run's end when the longer one took that
/// many, and is the longer run when it took fewer.
pub(crate) proof fn lemma_take_nl_prefix<U: CodeUnit>(s: Seq<U>, utf: bool, bsr: Bsr, pos: int, m: nat, want: nat)
    requires
        m <= want,
    ensures
        take_nl(s, utf, bsr, pos, want).0 >= m ==> take_nl(s, utf, bsr, pos, m).0 == m && take_nl(s, utf, bsr, pos, m).1
            <= take_nl(s, utf, bsr, pos, want).1,
        take_nl(s, utf, bsr, pos, want).0 < m ==> take_nl(s, utf, bsr, pos, m) == take_nl(s, utf, bsr, pos, want),
    decreases m,
{
    reveal_with_fuel(take_nl, 2);
    if m > 0 {
        if let Some(e) = nl_end(s, utf, bsr, pos) {
            lemma_take_nl_prefix(s, utf, bsr, e, (m - 1) as nat, (want - 1) as nat);
        }
    } else {
        lemma_take_nl_bounds(s, utf, bsr, pos, want);
    }
}

/// A run that took `m` or more is the run to `m` followed by the run from
/// where that ends.
pub(crate) proof fn lemma_take_nl_split<U: CodeUnit>(s: Seq<U>, utf: bool, bsr: Bsr, pos: int, m: nat, want: nat)
    requires
        m <= want,
        take_nl(s, utf, bsr, pos, want).0 >= m,
    ensures
        take_nl(s, utf, bsr, take_nl(s, utf, bsr, pos, m).1, (want - m) as nat) == (
            (take_nl(s, utf, bsr, pos, want).0 - m) as nat,
            take_nl(s, utf, bsr, pos, want).1,
        ),
    decreases m,
{
    reveal_with_fuel(take_nl, 2);
    if m > 0 {
        let e = nl_end(s, utf, bsr, pos)->0;
        lemma_take_nl_split(s, utf, bsr, e, (m - 1) as nat, (want - 1) as nat);
    }
}

/// Where `Machine::item_run`'s loop stands in a `\R` run from `pos0`
/// (`spec::run_so_far`, with [`take_nl`]): `count` `\R`s taken, ending at
/// `end`, are the start of the run that wants `want` (and of the one that
/// wants `min`, until it has them), and `floor` is where the minimum ended
/// once it was reached (`pos0` before).
#[verifier::opaque]
pub(crate) open spec fn nl_so_far<U: CodeUnit>(
    s: Seq<U>,
    utf: bool,
    bsr: Bsr,
    pos0: int,
    want: nat,
    min: nat,
    count: nat,
    end: int,
    floor: int,
) -> bool {
    let w = take_nl(s, utf, bsr, end, (want - count) as nat);
    let m = take_nl(s, utf, bsr, end, (min - count) as nat);
    &&& count <= want
    &&& take_nl(s, utf, bsr, pos0, want) == ((count + w.0) as nat, w.1)
    &&& (count <= min ==> take_nl(s, utf, bsr, pos0, min) == ((count + m.0) as nat, m.1))
    &&& (count >= min ==> floor == take_nl(s, utf, bsr, pos0, min).1)
    &&& (count < min ==> floor == pos0)
}

/// [`nl_so_far`] before the loop takes any.
pub(crate) proof fn lemma_nl_run_begin<U: CodeUnit>(s: Seq<U>, utf: bool, bsr: Bsr, pos0: int, want: nat, min: nat)
    ensures
        nl_so_far(s, utf, bsr, pos0, want, min, 0, pos0, pos0),
{
    reveal_with_fuel(take_nl, 2);
    reveal(nl_so_far);
}

/// [`nl_so_far`] after one more `\R`, which ends at `e`.
pub(crate) proof fn lemma_nl_run_next<U: CodeUnit>(
    s: Seq<U>,
    utf: bool,
    bsr: Bsr,
    pos0: int,
    want: nat,
    min: nat,
    count: nat,
    end: int,
    floor: int,
    e: int,
)
    requires
        nl_so_far(s, utf, bsr, pos0, want, min, count, end, floor),
        count < want,
        nl_end(s, utf, bsr, end) == Some(e),
    ensures
        nl_so_far(s, utf, bsr, pos0, want, min, count + 1, e, if count + 1 == min {
            e
        } else {
            floor
        }),
{
    reveal_with_fuel(take_nl, 2);
    reveal(nl_so_far);
    if count + 1 <= min {
        assert(take_nl(s, utf, bsr, e, 0) == (0nat, e));
    }
}

/// [`nl_so_far`] at the run's end, where the loop took all it wanted or no
/// `\R` starts (the lone-CR stop included, [`lemma_nl_none_at_end`]): the
/// run is what the loop took.
pub(crate) proof fn lemma_nl_run_end<U: CodeUnit>(
    s: Seq<U>,
    utf: bool,
    bsr: Bsr,
    pos0: int,
    want: nat,
    min: nat,
    count: nat,
    end: int,
    floor: int,
)
    requires
        nl_so_far(s, utf, bsr, pos0, want, min, count, end, floor),
        count == want || nl_end(s, utf, bsr, end) is None,
    ensures
        take_nl(s, utf, bsr, pos0, want) == (count, end),
        count >= min ==> floor == take_nl(s, utf, bsr, pos0, min).1,
{
    reveal_with_fuel(take_nl, 2);
    reveal(nl_so_far);
}

// ---- Boundaries of the `\R`s ----

/// `x` is a boundary of the `\R`s taken one after another from `from`.
pub(crate) open spec fn nl_bnd<U: CodeUnit>(s: Seq<U>, utf: bool, bsr: Bsr, from: int, x: int) -> bool
    decreases x - from,
{
    if x <= from {
        x == from
    } else {
        match nl_end(s, utf, bsr, from) {
            Some(e) => if from < e <= x {
                nl_bnd(s, utf, bsr, e, x)
            } else {
                false
            },
            None => false,
        }
    }
}

/// The boundary from `from` before `x`, for a boundary `x` above `from`:
/// where the last `\R` before `x` starts.
pub(crate) open spec fn prev_nl<U: CodeUnit>(s: Seq<U>, utf: bool, bsr: Bsr, from: int, x: int) -> int
    decreases x - from,
{
    if x <= from {
        from
    } else {
        match nl_end(s, utf, bsr, from) {
            Some(e) => if e >= x || e <= from {
                from
            } else {
                prev_nl(s, utf, bsr, e, x)
            },
            None => from,
        }
    }
}

/// The boundary before `x` is a boundary, below `x`, whose `\R` ends at
/// `x`.
pub(crate) proof fn lemma_prev_nl<U: CodeUnit>(s: Seq<U>, utf: bool, bsr: Bsr, from: int, x: int)
    requires
        from < x,
        nl_bnd(s, utf, bsr, from, x),
    ensures
        nl_bnd(s, utf, bsr, from, prev_nl(s, utf, bsr, from, x)),
        from <= prev_nl(s, utf, bsr, from, x) < x,
        nl_end(s, utf, bsr, prev_nl(s, utf, bsr, from, x)) == Some(x),
    decreases x - from,
{
    let e = nl_end(s, utf, bsr, from)->0;
    assert(nl_bnd(s, utf, bsr, e, x));
    reveal_with_fuel(nl_bnd, 2);
    assert(e <= x);
    if e < x {
        lemma_prev_nl(s, utf, bsr, e, x);
        let b = prev_nl(s, utf, bsr, e, x);
        assert(nl_bnd(s, utf, bsr, from, b));
    }
}

/// Boundaries compose: a boundary from a boundary from `a` is one from
/// `a`.
pub(crate) proof fn lemma_nl_bnd_trans<U: CodeUnit>(s: Seq<U>, utf: bool, bsr: Bsr, a: int, b: int, c: int)
    requires
        nl_bnd(s, utf, bsr, a, b),
        nl_bnd(s, utf, bsr, b, c),
    ensures
        nl_bnd(s, utf, bsr, a, c),
    decreases b - a,
{
    if b > a {
        let e = nl_end(s, utf, bsr, a)->0;
        lemma_nl_bnd_trans(s, utf, bsr, e, b, c);
        assert(b <= c);
        reveal_with_fuel(nl_bnd, 2);
    }
}

/// A run's end is a boundary of the `\R`s from where it started.
pub(crate) proof fn lemma_take_nl_bnd<U: CodeUnit>(s: Seq<U>, utf: bool, bsr: Bsr, pos: int, want: nat)
    ensures
        nl_bnd(s, utf, bsr, pos, take_nl(s, utf, bsr, pos, want).1),
    decreases want,
{
    reveal_with_fuel(take_nl, 2);
    if want > 0 {
        if let Some(e) = nl_end(s, utf, bsr, pos) {
            lemma_nl_end_within(s, utf, bsr, pos);
            lemma_take_nl_bnd(s, utf, bsr, e, (want - 1) as nat);
            lemma_take_nl_bounds(s, utf, bsr, e, (want - 1) as nat);
            let x = take_nl(s, utf, bsr, pos, want).1;
            assert(nl_bnd(s, utf, bsr, e, x));
            reveal_with_fuel(nl_bnd, 2);
        }
    }
}

// ---- Locality (LZ1's cut windows) ----

/// `nl_end` is local: in a valid stretch `[wf, f)`, a `\R` at `x` inside
/// it that ends by `f`, or none, is the same in the window cut at `f`.
/// (A lone CR just before `f` reads the unit at `f`; the cut has none,
/// and the window's is no LF, or the `\R` would end past `f`.)
pub(crate) proof fn lemma_nl_end_local<U: CodeUnit>(w: Seq<U>, wf: int, f: int, utf: bool, bsr: Bsr, x: int)
    requires
        0 <= wf <= x < f <= w.len(),
        first_bad(w.subrange(wf, f)) == f - wf,
        nl_end(w, utf, bsr, x) matches Some(e) ==> e <= f,
    ensures
        nl_end(w.subrange(0, f), utf, bsr, x) == nl_end(w, utf, bsr, x),
{
    let c = w.subrange(0, f);
    lemma_char_at_local(w, wf, f, utf, x);
    lemma_char_len(w, utf, x);
    if let Some((ch, n)) = char_at_spec(w, utf, x) {
        if x + n < f {
            assert(c[x + n] == w[x + n]);
        }
    }
}

/// A run of `\R`s is local: in a valid stretch `[wf, f)`, a run from `pos`
/// that ends below `f`, or by `f` when it took all it wanted, takes the
/// same `\R`s in the window cut at `f`.
pub(crate) proof fn lemma_take_nl_local<U: CodeUnit>(w: Seq<U>, wf: int, f: int, utf: bool, bsr: Bsr, pos: int, want: nat)
    requires
        0 <= wf <= pos,
        wf <= f <= w.len(),
        first_bad(w.subrange(wf, f)) == f - wf,
        take_nl(w, utf, bsr, pos, want).1 < f || (take_nl(w, utf, bsr, pos, want).0 == want && take_nl(w, utf, bsr, pos, want).1
            <= f),
    ensures
        take_nl(w.subrange(0, f), utf, bsr, pos, want) == take_nl(w, utf, bsr, pos, want),
    decreases want,
{
    reveal_with_fuel(take_nl, 2);
    if want > 0 {
        if let Some(e) = nl_end(w, utf, bsr, pos) {
            lemma_nl_end_within(w, utf, bsr, pos);
            lemma_take_nl_bounds(w, utf, bsr, e, (want - 1) as nat);
            lemma_nl_end_local(w, wf, f, utf, bsr, pos);
            lemma_take_nl_local(w, wf, f, utf, bsr, e, (want - 1) as nat);
        } else if pos < f {
            lemma_nl_end_local(w, wf, f, utf, bsr, pos);
        } else {
            lemma_nl_none_at_end(w.subrange(0, f), utf, bsr);
        }
    }
}

/// [`give_back_n`] for `\R` is local: from `pos` below `f`, above the
/// floor, it reads only below `pos`, the same in the window cut at `f`.
pub(crate) proof fn lemma_give_back_n_local<U: CodeUnit>(prog: Program<U>, w: Seq<U>, f: int, pos: int, floor: int)
    requires
        floor < pos < f <= w.len(),
    ensures
        give_back_n(prog, w.subrange(0, f), Inst::AnyNewline, pos, floor) == give_back_n(prog, w, Inst::AnyNewline, pos, floor),
{
    let c = w.subrange(0, f);
    lemma_back_char_local(w, f, pos - 1, floor);
    lemma_back_char_le(w, pos - 1, floor);
    if let Some(b) = give_back_spec(prog, w, Inst::Any, pos, floor) {
        assert(b < f);
        if 1 <= b {
            assert(c[b] == w[b] && c[b - 1] == w[b - 1]);
        }
    }
}

// ---- The spec's repeat is the old one but for `\R` ----

/// [`nrep_start`] and [`nrep_back`] are `rep_start` and `rep_back` for
/// every repeat but a `\R` one, and so are their read bounds.
pub(crate) proof fn lemma_nrep_plain<U: CodeUnit>(
    prog: Program<U>,
    s: Seq<U>,
    pc: int,
    pos: int,
    aux: int,
    min: u32,
    max: u32,
    mode: RepeatMode,
    f: int,
)
    requires
        !nl_rep(prog, pc),
    ensures
        nrep_start(prog, s, pc, pos, min, max, mode) == rep_start(prog, s, pc, pos, min, max, mode),
        nrep_back(prog, s, pc, pos, aux) == rep_back(prog, s, pc, pos, aux),
        nrep_start_within(prog, s, pc, pos, min, max, mode, f) == rep_start_within(prog, s, pc, pos, min, max, mode, f),
        nrep_back_within(prog, s, pc, pos, f) == rep_back_within(prog, s, pc, pos, f),
{
}

/// The give-back is `give_back_spec` for every item but `\R`.
pub(crate) proof fn lemma_give_back_n_plain<U: CodeUnit>(prog: Program<U>, s: Seq<U>, item: Inst, pos: int, floor: int)
    requires
        !(item is AnyNewline),
        !(item is NlWide),
    ensures
        give_back_n(prog, s, item, pos, floor) == give_back_spec(prog, s, item, pos, floor),
{
}

// ---- Locality of the repeat's steps ----

/// A repeat's step is local (VS3's `lemma_rep_start_local`, with `\R`): in
/// UTF mode, in a valid stretch `[wf, f)` that ends where no character
/// starts, a repeat at `pos` inside it whose reads stay within `f` steps
/// the same way in the window cut at `f`.
pub(crate) proof fn lemma_nrep_start_local<U: CodeUnit>(
    prog: Program<U>,
    w: Seq<U>,
    wf: int,
    f: int,
    pc: int,
    pos: int,
    min: u32,
    max: u32,
    mode: RepeatMode,
)
    requires
        prog.utf,
        0 <= wf <= pos < f <= w.len(),
        first_bad(w.subrange(wf, f)) == f - wf,
        f == w.len() || !U::spec_char_at(w, f),
        nrep_start_within(prog, w, pc, pos, min, max, mode, f),
    ensures
        nrep_start(prog, w.subrange(0, f), pc, pos, min, max, mode) == nrep_start(prog, w, pc, pos, min, max, mode),
{
    if !nl_rep(prog, pc) {
        lemma_rep_start_local(prog, w, wf, f, pc, pos, min, max, mode);
    } else {
        let (utf, bsr) = (prog.utf, prog.bsr);
        let want = rep_want(min, max, mode);
        lemma_take_nl_local(w, wf, f, utf, bsr, pos, want);
        lemma_take_nl_bounds(w, utf, bsr, pos, want);
        if min as nat <= want {
            lemma_take_nl_prefix(w, utf, bsr, pos, min as nat, want);
            lemma_take_nl_bounds(w, utf, bsr, pos, min as nat);
            lemma_take_nl_local(w, wf, f, utf, bsr, pos, min as nat);
        }
    }
}

/// Backtracking onto a repeat's choice point is local (VS3's
/// `lemma_rep_back_local`, with `\R`): at a run's end `pos` inside a valid
/// stretch `[wf, f)` that ends where no character starts, where a lazy
/// repeat's next `\R` ends by `f`, it answers the same in the window cut
/// at `f`. A greedy `\R` gives back by what [`give_back_n`] reads, below
/// `pos`.
pub(crate) proof fn lemma_nrep_back_local<U: CodeUnit>(prog: Program<U>, w: Seq<U>, wf: int, f: int, pc: int, pos: int, aux: int)
    requires
        prog.utf,
        0 <= wf <= pos < f <= w.len(),
        first_bad(w.subrange(wf, f)) == f - wf,
        f == w.len() || !U::spec_char_at(w, f),
        nrep_back_within(prog, w, pc, pos, f),
    ensures
        nrep_back(prog, w.subrange(0, f), pc, pos, aux) == nrep_back(prog, w, pc, pos, aux),
{
    if !nl_rep(prog, pc) {
        lemma_rep_back_local(prog, w, wf, f, pc, pos, aux);
    } else {
        if let Inst::RepeatOne { mode, .. } = prog.insts@[pc] {
            if mode == RepeatMode::Lazy {
                lemma_nl_end_local(w, wf, f, prog.utf, prog.bsr, pos);
            } else if mode == RepeatMode::Greedy && aux < pos {
                lemma_give_back_n_local(prog, w, f, pos, aux);
                lemma_give_back_n_wide(prog, w, pos, aux);
                lemma_give_back_n_wide(prog, w.subrange(0, f), pos, aux);
            }
        }
    }
}

// ---- The frames: a greedy run's end is a boundary from its floor ----

/// What a greedy `\R` choice point with floor `fl` at `pos` is proved
/// for: `pos` above `fl` is a boundary of the `\R`s from `fl`, which is
/// not inside a character.
pub(crate) open spec fn nl_back_ok<U: CodeUnit>(s: Seq<U>, utf: bool, bsr: Bsr, fl: int, pos: int) -> bool {
    &&& 0 <= fl < pos <= s.len()
    &&& next_ok(s, utf, fl)
    &&& nl_bnd(s, utf, bsr, fl, pos)
}

/// Where the frames are proved: outside UTF mode, under
/// `PCRE2_BSR_ANYCRLF` (every `\R` is one ASCII character or a CRLF), or
/// at 8 bits, where `back_char` walks back over a NEL, LS or PS whole.
/// (In UTF-16 and UTF-32 those three are single units, but `CodeUnit`
/// does not yet state how long a wide character is, which a give-back
/// over a multi-unit one would need; JIT-NL1, "Not yet".)
pub(crate) open spec fn nl_backs<U: CodeUnit>(utf: bool, bsr: Bsr) -> bool {
    !utf || bsr == Bsr::AnyCrLf || U::WIDTH == Width::W8
}

/// In a valid stretch from the walk position `i`, the walk reaches every
/// unit that continues no character.
proof fn lemma_walk_reach<U: CodeUnit>(t: Seq<U>, i: int, j: int)
    requires
        0 <= i <= j < t.len(),
        bad_from(t, i) == t.len(),
        !t[j].spec_continuation(),
    ensures
        bad_from(t, j) == t.len(),
    decreases t.len() - i,
{
    U::lemma_bad_from_unfold(t, i);
    U::lemma_char_shape(t, i);
    let st = U::spec_step(t, i);
    if j > i {
        if j < st {
            assert(t[j].spec_continuation());
        } else {
            lemma_walk_reach(t, st, j);
        }
    }
}

/// In UTF mode, in a window valid from `wf`, a character at `b` that is
/// not inside one is well formed: `char_at_spec` reads it whole, its
/// units after the first continue it, and the unit after it is the end or
/// continues none.
proof fn lemma_char_next<U: CodeUnit>(s: Seq<U>, wf: int, b: int)
    requires
        valid_from(s, wf, true),
        0 <= wf <= b < s.len(),
        !s[b].spec_continuation(),
    ensures
        char_at_spec(s, true, b) matches Some((_, n)) && {
            &&& n == U::spec_step(s, b) - b
            &&& 1 <= n
            &&& b + n <= s.len()
            &&& next_ok(s, true, b + n)
            &&& (!s[b].spec_single() ==> n >= 2)
            &&& forall|j: int| b < j < b + n ==> (#[trigger] s[j]).spec_continuation()
        },
{
    let len = s.len() as int;
    lemma_valid_char_at(s, wf, len, b);
    U::lemma_char_shape(s, b);
    U::lemma_char_ends(s, b);
    U::lemma_char_some(s, b);
    reveal(char_at_spec);
    let st = U::spec_step(s, b);
    let t = s.subrange(wf, len);
    let j = b - wf;
    assert(t[j] == s[b]);
    lemma_walk_reach(t, 0, j);
    assert(t.subrange(j, j + (st - b)) =~= s.subrange(b, st));
    U::lemma_char_local(s, b, t, j);
    U::lemma_bad_from_unfold(t, j);
    let tj = st - wf;
    if tj < t.len() {
        U::lemma_bad_from_unfold(t, tj);
        U::lemma_char_shape(t, tj);
        assert(t[tj] == s[st]);
    }
}

/// One `\R` from a position not inside a character, in a window valid
/// from `wf`, ends at one not inside a character.
proof fn lemma_nl_step_next_ok<U: CodeUnit>(s: Seq<U>, wf: int, utf: bool, bsr: Bsr, b: int)
    requires
        valid_from(s, wf, utf),
        0 <= wf <= b,
        next_ok(s, utf, b),
        nl_end(s, utf, bsr, b) is Some,
    ensures
        next_ok(s, utf, nl_end(s, utf, bsr, b)->0),
{
    if utf {
        lemma_nl_end_within(s, utf, bsr, b);
        lemma_char_next(s, wf, b);
        let (c, n) = char_at_spec(s, utf, b)->0;
        if c == 0x0d && b + n < s.len() && s[b + n].spec_value() == 0x0a {
            lemma_ascii_read(s, utf, b, c, n);
            U::lemma_unit_ascii(s[b + 1]);
            U::lemma_ascii_char(s, b + 1);
            lemma_char_next(s, wf, b + 1);
        }
    }
}

/// Every boundary of the `\R`s from a position not inside a character, in
/// a window valid from `wf`, is not inside one.
proof fn lemma_nl_bnd_next_ok<U: CodeUnit>(s: Seq<U>, wf: int, utf: bool, bsr: Bsr, from: int, x: int)
    requires
        valid_from(s, wf, utf),
        0 <= wf <= from,
        next_ok(s, utf, from),
        nl_bnd(s, utf, bsr, from, x),
    ensures
        next_ok(s, utf, x),
    decreases x - from,
{
    if x > from {
        let e = nl_end(s, utf, bsr, from)->0;
        lemma_nl_step_next_ok(s, wf, utf, bsr, from);
        lemma_nl_bnd_next_ok(s, wf, utf, bsr, e, x);
    }
}

/// No boundary above the floor splits a CRLF: the `\R` before it would
/// have taken the LF with the CR.
proof fn lemma_nl_no_split<U: CodeUnit>(s: Seq<U>, wf: int, utf: bool, bsr: Bsr, fl: int, q: int)
    requires
        valid_from(s, wf, utf),
        0 <= wf <= fl < q,
        next_ok(s, utf, fl),
        nl_bnd(s, utf, bsr, fl, q),
    ensures
        !lf_after_cr(s, fl, q),
{
    lemma_prev_nl(s, utf, bsr, fl, q);
    let p = prev_nl(s, utf, bsr, fl, q);
    lemma_nl_bnd_next_ok(s, wf, utf, bsr, fl, p);
    lemma_nl_end_within(s, utf, bsr, p);
    let (c, n) = char_at_spec(s, utf, p)->0;
    if c < 0x80 {
        lemma_ascii_read(s, utf, p, c, n);
    } else if !utf || s[p].spec_single() {
        reveal(char_at_spec);
        assert(n == 1);
    } else {
        lemma_char_next(s, wf, p);
        U::lemma_unit_ascii(s[q - 1]);
    }
}

/// At 8 bits, `back_char` from `x` walks back over continuation units to
/// the character's start `q`, at or above the floor.
proof fn lemma_back_walk<U: CodeUnit>(s: Seq<U>, q: int, x: int, fl: int)
    requires
        U::WIDTH == Width::W8,
        0 <= fl <= q <= x < s.len(),
        !s[q].spec_continuation(),
        forall|j: int| q < j <= x ==> (#[trigger] s[j]).spec_continuation(),
    ensures
        back_char_spec(s, x, fl) == q,
    decreases x - q,
{
    if x > q {
        assert(s[x].spec_continuation());
        lemma_back_walk(s, q, x - 1, fl);
    }
}

/// The give-back from a greedy `\R` choice point that [`nl_back_ok`]
/// covers returns to the boundary before it ([`prev_nl`]): one character
/// back, a CRLF as one, and never into a CRLF above the floor.
/// The repeat's mode is [`nl_utf`]'s (VS-nlw-rep: UTF mode for the view's
/// `NlWide`).
pub(crate) proof fn lemma_nl_give_back<U: CodeUnit>(prog: Program<U>, s: Seq<U>, wf: int, pc: int, fl: int, pos: int)
    requires
        nl_rep(prog, pc),
        valid_from(s, wf, nl_utf(prog, pc)),
        0 <= wf <= fl,
        nl_back_ok(s, nl_utf(prog, pc), prog.bsr, fl, pos),
        nl_backs::<U>(nl_utf(prog, pc), prog.bsr),
    ensures
        give_back_n(prog, s, prog.insts@[pc + 1], pos, fl) == Some(prev_nl(s, nl_utf(prog, pc), prog.bsr, fl, pos)),
{
    let (utf, bsr) = (nl_utf(prog, pc), prog.bsr);
    let item = prog.insts@[pc + 1];
    lemma_nl_back1(prog, s, item, pos, fl);
    lemma_prev_nl(s, utf, bsr, fl, pos);
    let q = prev_nl(s, utf, bsr, fl, pos);
    lemma_nl_bnd_next_ok(s, wf, utf, bsr, fl, q);
    lemma_nl_end_within(s, utf, bsr, q);
    let (c, n) = char_at_spec(s, utf, q)->0;
    if c < 0x80 {
        lemma_ascii_read(s, utf, q, c, n);
        U::lemma_unit_ascii(s[q]);
        if c == 0x0d && q + 1 < s.len() && s[q + 1].spec_value() == 0x0a {
            U::lemma_unit_ascii(s[q + 1]);
            assert(nl_back1(prog, s, item, pos, fl) ==Some(q + 1));
        } else {
            assert(nl_back1(prog, s, item, pos, fl) ==Some(q));
            if q > fl {
                lemma_nl_no_split(s, wf, utf, bsr, fl, q);
            }
        }
    } else if !utf || s[q].spec_single() {
        reveal(char_at_spec);
        assert(n == 1);
        U::lemma_unit_ascii(s[q]);
        assert(nl_back1(prog, s, item, pos, fl) ==Some(q));
    } else {
        lemma_char_next(s, wf, q);
        U::lemma_unit_ascii(s[q]);
        assert(bsr == Bsr::Unicode);
        lemma_back_walk(s, q, q + n - 1, fl);
        assert(nl_back1(prog, s, item, pos, fl) ==Some(q));
    }
}

/// In a window valid from `wf`, every greedy choice point a `\R` repeat
/// pushes from a position `pos` not inside a character meets
/// [`nl_back_ok`]: its run's end is a boundary of the `\R`s from its
/// floor, where the minimum ended.
pub(crate) proof fn lemma_nrep_start_frame<U: CodeUnit>(
    prog: Program<U>,
    s: Seq<U>,
    wf: int,
    pc: int,
    pos: int,
    min: u32,
    max: u32,
    mode: RepeatMode,
)
    requires
        nl_rep(prog, pc),
        valid_from(s, wf, nl_utf(prog, pc)),
        0 <= wf <= pos <= s.len(),
        next_ok(s, nl_utf(prog, pc), pos),
    ensures
        mode == RepeatMode::Greedy ==> (nrep_start(prog, s, pc, pos, min, max, mode) matches RepNext::Go(
            e,
            Some(Choice::Rep(p, x, a)),
        ) ==> p == pc && x == e && nl_back_ok(s, nl_utf(prog, pc), prog.bsr, a, x)),
{
    let (utf, bsr) = (nl_utf(prog, pc), prog.bsr);
    let want = rep_want(min, max, mode);
    let t = take_nl(s, utf, bsr, pos, want);
    lemma_take_nl_bounds(s, utf, bsr, pos, want);
    if mode == RepeatMode::Greedy && t.0 >= min {
        let fl = take_nl(s, utf, bsr, pos, min as nat).1;
        lemma_take_nl_prefix(s, utf, bsr, pos, min as nat, want);
        lemma_take_nl_bounds(s, utf, bsr, pos, min as nat);
        lemma_take_nl_split(s, utf, bsr, pos, min as nat, want);
        lemma_take_nl_bnd(s, utf, bsr, pos, min as nat);
        lemma_take_nl_bnd(s, utf, bsr, fl, (want - min) as nat);
        lemma_nl_bnd_next_ok(s, wf, utf, bsr, pos, fl);
    }
}

/// Every greedy choice point a `\R` repeat keeps after giving back meets
/// [`nl_back_ok`] again, when the one it gave back from did: the give-back
/// returns to the boundary before its end, a boundary, whose `\R` ends
/// there.
pub(crate) proof fn lemma_nrep_back_frame<U: CodeUnit>(prog: Program<U>, s: Seq<U>, wf: int, pc: int, pos: int, aux: int)
    requires
        nl_rep(prog, pc),
        prog.insts@[pc] matches Inst::RepeatOne { mode, .. } && mode == RepeatMode::Greedy,
        valid_from(s, wf, nl_utf(prog, pc)),
        0 <= wf <= aux,
        nl_backs::<U>(nl_utf(prog, pc), prog.bsr),
        nl_back_ok(s, nl_utf(prog, pc), prog.bsr, aux, pos),
    ensures
        nrep_back(prog, s, pc, pos, aux) matches RepNext::Go(b, c) && b == prev_nl(s, nl_utf(prog, pc), prog.bsr, aux, pos)
            && aux <= b < pos && nl_end(s, nl_utf(prog, pc), prog.bsr, b) == Some(pos) && (c matches Some(Choice::Rep(p, x, a))
            ==> p == pc && x == b && a == aux && nl_back_ok(s, nl_utf(prog, pc), prog.bsr, a, x)),
{
    lemma_nl_give_back(prog, s, wf, pc, aux, pos);
    lemma_prev_nl(s, nl_utf(prog, pc), prog.bsr, aux, pos);
}

// ---- Worked examples ----

/// A CRLF is one `\R` of a run, and goes back as one: over CR, LF, a run
/// of `\R`s from 0 takes one, ending at 2, and the give-back from 2 with
/// floor 0 returns to 0, in either mode and under either convention. A
/// give-back of one unit answers 1, inside the CRLF.
pub(crate) proof fn lemma_nl_rep_crlf<U: CodeUnit>(prog: Program<U>, s: Seq<U>)
    requires
        s.len() == 2,
        s[0].spec_value() == 0x0d,
        s[1].spec_value() == 0x0a,
    ensures
        take_nl(s, prog.utf, prog.bsr, 0, 2) == (1nat, 2int),
        give_back_n(prog, s, Inst::AnyNewline, 2, 0) == Some(0int),
{
    U::lemma_unit_ascii(s[0]);
    U::lemma_unit_ascii(s[1]);
    reveal(char_at_spec);
    reveal_with_fuel(take_nl, 3);
    assert(nl_end(s, prog.utf, prog.bsr, 0) == Some(2int));
    assert(nl_end(s, prog.utf, prog.bsr, 2) is None);
}

/// A run that starts on the LF of a CRLF gives back only the LF: over CR,
/// LF, a greedy `\R*` at `pc` from 1 takes the LF, ending at 2 with its
/// choice point's floor at 1, and backtracking onto it returns to 1, not
/// to the CR below the floor, and keeps no choice point.
pub(crate) proof fn lemma_nl_rep_lf_floor<U: CodeUnit>(prog: Program<U>, s: Seq<U>, pc: int)
    requires
        nl_vm(prog, pc),
        prog.insts@[pc] == (Inst::RepeatOne { min: 0, max: u32::MAX, mode: RepeatMode::Greedy }),
        s.len() == 2,
        s[0].spec_value() == 0x0d,
        s[1].spec_value() == 0x0a,
    ensures
        nrep_start(prog, s, pc, 1, 0, u32::MAX, RepeatMode::Greedy) == RepNext::Go(2int, Some(Choice::Rep(pc, 2int, 1int))),
        nrep_back(prog, s, pc, 2, 1) == RepNext::Go(1int, None),
{
    U::lemma_unit_ascii(s[0]);
    U::lemma_unit_ascii(s[1]);
    reveal(char_at_spec);
    let (utf, bsr) = (prog.utf, prog.bsr);
    let want = rep_want(0, u32::MAX, RepeatMode::Greedy);
    assert(want == usize::MAX as nat);
    assert(nl_end(s, utf, bsr, 1) == Some(2int));
    assert(nl_end(s, utf, bsr, 2) is None);
    reveal_with_fuel(take_nl, 2);
    assert(take_nl(s, utf, bsr, 2, (want - 1) as nat) == (0nat, 2int));
    assert(take_nl(s, utf, bsr, 1, want) == (1nat, 2int));
    assert(take_nl(s, utf, bsr, 1, 0) == (0nat, 1int));
    assert(give_back_spec(prog, s, Inst::Any, 2, 1) == Some(1int));
    assert(!lf_after_cr(s, 1, 1));
}

// ---- The state model (slice 2c) ----

/// [`vm_run_c`](super::spec::vm_run_c) is stuck on a `\R` repeat: its
/// `rep_start` and `rep_back` are (the repeat is no local item's,
/// [`lemma_nl_rep_not_local`]), its item is a `\R` ([`nl_at`]), and a
/// stuck repeat's run has no answer.
pub(crate) proof fn lemma_nl_rep_c<U: CodeUnit>(
    prog: Program<U>,
    v: AttemptView<U>,
    c: Config,
    stack: Seq<ChoiceC>,
    fuel: nat,
    pc: int,
)
    requires
        nl_rep(prog, pc),
    ensures
        prog.insts@[pc + 1] is AnyNewline ==> nl_at(prog, pc + 1),
        !xg_rep(prog, pc),
        forall|s: Seq<U>, pos: int, min: u32, max: u32, mode: RepeatMode| #[trigger] rep_start(prog, s, pc, pos, min, max, mode) is Stuck,
        forall|s: Seq<U>, pos: int, aux: int| #[trigger] rep_back(prog, s, pc, pos, aux) is Stuck,
        vm_rep_c(prog, v, c, RepNext::Stuck, stack, fuel) is None,
{
    lemma_nl_rep_not_local(prog, pc);
    reveal_with_fuel(vm_rep_c, 1);
}

/// The static-boundary run [`vm_run_cs`](super::spec::vm_run_cs) steps a
/// repeat by [`nrep_start`] and backtracks onto its choice point by
/// [`nrep_back`], as [`vm_run_cv`] does for every repeat but a `\X` one
/// (#1784): both answer as `spec::rep_at` says, so the lemmas equating the
/// two runs carry a `\R` repeat's answer as they carry a local item's.
pub(crate) proof fn lemma_nrep_at<U: CodeUnit>(
    prog: Program<U>,
    s: Seq<U>,
    pc: int,
    pos: int,
    aux: int,
    min: u32,
    max: u32,
    mode: RepeatMode,
)
    ensures
        rep_at(prog, nrep_start(prog, s, pc, pos, min, max, mode), pc),
        rep_at(prog, nrep_back(prog, s, pc, pos, aux), pc),
{
    lemma_rep_at(prog, s, pc, pos, aux, min, max, mode);
}

/// A local item's repeat is no `\R` one: [`nrep_start`] and [`nrep_back`]
/// are `rep_start` and `rep_back` there, so a proof of the static-boundary
/// run over local repeats reads them unchanged.
pub(crate) proof fn lemma_local_not_nl<U>(prog: Program<U>, pc: int)
    requires
        rep_local(prog, pc),
    ensures
        !nl_rep(prog, pc),
        !xg_rep(prog, pc),
{
    if nl_rep(prog, pc) {
        lemma_nl_rep_not_local(prog, pc);
    }
    if xg_rep(prog, pc) {
        super::xrep::lemma_xg_rep_not_local(prog, pc);
    }
}

/// The state model steps a `\R` repeat by [`nrep_start`]: [`vm_run_cv`]'s
/// `RepeatOne` arm, for a `\R` repeat (no `\X` one,
/// [`lemma_nl_rep_not_local`]). `spec::lemma_back_cv_rep` states the
/// backtracking step, by [`nrep_back`].
pub(crate) proof fn lemma_run_cv_nrep<U: CodeUnit>(prog: Program<U>, v: AttemptView<U>, c: Config, stack: Seq<ChoiceC>, fuel: nat)
    requires
        nl_rep(prog, c.pc),
        fuel > 0,
    ensures
        prog.insts@[c.pc] matches Inst::RepeatOne { min, max, mode } && vm_run_cv(prog, v, c, stack, fuel) == vm_rep_cv(
            prog,
            v,
            c,
            nrep_start(prog, v.s, c.pc, c.pos, min, max, mode),
            stack,
            (fuel - 1) as nat,
        ),
{
    lemma_nl_rep_not_local(prog, c.pc);
    reveal_with_fuel(vm_run_cv, 1);
    reveal_with_fuel(vm_back_cv, 1);
    reveal_with_fuel(vm_rep_cv, 1);
}

/// `\R+` over CR, LF in the state model: the repeat takes the CRLF as one
/// `\R`, goes on past it at 2, and keeps no choice point (its minimum
/// ended there too).
pub(crate) proof fn lemma_nl_rep_cv_crlf<U: CodeUnit>(prog: Program<U>, v: AttemptView<U>, c: Config, stack: Seq<ChoiceC>, fuel: nat)
    requires
        nl_vm(prog, c.pc),
        prog.insts@[c.pc] == (Inst::RepeatOne { min: 1, max: u32::MAX, mode: RepeatMode::Greedy }),
        v.s.len() == 2,
        v.s[0].spec_value() == 0x0d,
        v.s[1].spec_value() == 0x0a,
        c.pos == 0,
        fuel > 0,
    ensures
        vm_run_cv(prog, v, c, stack, fuel) == vm_run_cv(prog, v, moved(c, c.pc + 2, 2), stack, (fuel - 1) as nat),
{
    let s = v.s;
    U::lemma_unit_ascii(s[0]);
    U::lemma_unit_ascii(s[1]);
    reveal(char_at_spec);
    let (utf, bsr) = (prog.utf, prog.bsr);
    let want = rep_want(1, u32::MAX, RepeatMode::Greedy);
    assert(want == usize::MAX as nat);
    assert(nl_end(s, utf, bsr, 0) == Some(2int));
    assert(nl_end(s, utf, bsr, 2) is None);
    reveal_with_fuel(take_nl, 2);
    assert(take_nl(s, utf, bsr, 2, (want - 1) as nat) == (0nat, 2int));
    assert(take_nl(s, utf, bsr, 2, 0) == (0nat, 2int));
    assert(take_nl(s, utf, bsr, 0, want) == (1nat, 2int));
    assert(take_nl(s, utf, bsr, 0, 1) == (1nat, 2int));
    assert(nrep_start(prog, s, c.pc, 0, 1, u32::MAX, RepeatMode::Greedy) == RepNext::Go(2int, None));
    lemma_run_cv_nrep(prog, v, c, stack, fuel);
    reveal_with_fuel(vm_run_cv, 1);
    reveal_with_fuel(vm_back_cv, 1);
    reveal_with_fuel(vm_rep_cv, 1);
}

/// Backtracking onto a greedy `\R*` that took CR, LF from 0 gives the
/// CRLF back as one: on at 0, past the repeat, with no choice point left.
pub(crate) proof fn lemma_nl_rep_cv_back_crlf<U: CodeUnit>(
    prog: Program<U>,
    v: AttemptView<U>,
    x: Config,
    stack: Seq<ChoiceC>,
    k: nat,
)
    requires
        nl_vm(prog, x.pc),
        prog.insts@[x.pc] == (Inst::RepeatOne { min: 0, max: u32::MAX, mode: RepeatMode::Greedy }),
        v.s.len() == 2,
        v.s[0].spec_value() == 0x0d,
        v.s[1].spec_value() == 0x0a,
        x.pos == 2,
    ensures
        vm_back_cv(prog, v, stack.push(ChoiceC::Rep(x, 0)), k + 1) == vm_run_cv(prog, v, moved(x, x.pc + 2, 0), stack, k),
{
    let st = stack.push(ChoiceC::Rep(x, 0));
    lemma_nl_rep_crlf(prog, v.s);
    assert(nrep_back(prog, v.s, x.pc, 2, 0) == RepNext::Go(0int, None));
    assert(st.last() == ChoiceC::Rep(x, 0));
    assert(st.drop_last() == stack);
    lemma_back_cv_rep(prog, v, st, k);
    reveal_with_fuel(vm_run_cv, 1);
    reveal_with_fuel(vm_back_cv, 1);
    reveal_with_fuel(vm_rep_cv, 1);
}

/// `PCRE2_BSR_ANYCRLF` leaves VT out of a `\R` run, and Unicode's takes
/// it: over CR, LF, VT, a run of up to three `\R`s from 0 takes the CRLF
/// alone, ending at 2, under the first, and the CRLF and the VT, ending at
/// 3, under the second.
pub(crate) proof fn lemma_nl_rep_anycrlf<U: CodeUnit>(s: Seq<U>, utf: bool)
    requires
        s.len() == 3,
        s[0].spec_value() == 0x0d,
        s[1].spec_value() == 0x0a,
        s[2].spec_value() == 0x0b,
    ensures
        take_nl(s, utf, Bsr::AnyCrLf, 0, 3) == (1nat, 2int),
        take_nl(s, utf, Bsr::Unicode, 0, 3) == (2nat, 3int),
{
    U::lemma_unit_ascii(s[0]);
    U::lemma_unit_ascii(s[1]);
    U::lemma_unit_ascii(s[2]);
    reveal(char_at_spec);
    reveal_with_fuel(take_nl, 4);
    assert(nl_end(s, utf, Bsr::AnyCrLf, 0) == Some(2int));
    assert(nl_end(s, utf, Bsr::AnyCrLf, 2) is None);
    assert(nl_end(s, utf, Bsr::Unicode, 0) == Some(2int));
    assert(nl_end(s, utf, Bsr::Unicode, 2) == Some(3int));
    assert(nl_end(s, utf, Bsr::Unicode, 3) is None);
}

// ---- The machine's steps (slice 2b) ----

/// What `Machine::item_run` did for a `\R` repeat from `at`, ending as
/// `after`: nothing the spec reads changed but the position, and it took
/// [`take_nl`]'s run, `count` `\R`s to `end`, its minimum ending at
/// `floor`. Opaque, so that callers carry it without weighing it (the
/// twin of `exec::xg_ran`).
#[verifier::opaque]
pub(crate) open spec fn nl_ran<'a, 's, U: CodeUnit>(
    at: &Machine<'a, 's, U>,
    after: &Machine<'a, 's, U>,
    want: nat,
    min: nat,
    count: nat,
    end: int,
    floor: int,
) -> bool {
    let s = at.input.subject@;
    &&& after.kept_cfg(at)
    &&& take_nl(s, at.prog.utf, at.prog.bsr, at.pos as int, want) == (count, end)
    &&& (count >= min ==> floor == take_nl(s, at.prog.utf, at.prog.bsr, at.pos as int, min).1)
}

/// A repeat whose item fails at once on too few units
/// (`spec::any_unit_spec`) is no `\R` repeat ([`lemma_nl_no_quick`]).
pub(crate) proof fn lemma_nrep_no_quick<U: CodeUnit>(prog: Program<U>, pc: int)
    requires
        0 <= pc && pc + 1 < prog.insts@.len(),
        any_unit_spec(prog, prog.insts@[pc + 1]),
    ensures
        !nl_rep(prog, pc),
{
    if nl_rep(prog, pc) {
        lemma_nl_no_quick(prog, pc);
    }
}

/// A step of a `RepeatOne` that is memoized or over an item other than
/// `\R` is one `Machine::nrep_stepped` allows.
pub(crate) proof fn lemma_nrep_off<'a, 's, U: CodeUnit>(
    at: &Machine<'a, 's, U>,
    after: &Machine<'a, 's, U>,
    r: Result<Step, i32>,
    inst: Inst,
    memo: bool,
)
    requires
        memo || !nl_rep(*at.prog, at.pc as int),
    ensures
        at.nrep_stepped(after, r, inst, memo),
{
    reveal(Machine::nrep_stepped);
}

/// The `RepeatOne { min, max, mode }` over `\R` that began at `at` and took
/// its run of `\R`s ([`nl_ran`], carried by `exec::xg_carry`) as `mid`,
/// whose tail ended as `after` with `r` (`Machine::tail_moved`), stepped as
/// `Machine::nrep_stepped` says: [`nrep_start`]'s step (the twin of
/// `exec::lemma_tail_xstepped`).
pub(crate) proof fn lemma_tail_nstepped<'a, 's, U: CodeUnit>(
    at: &Machine<'a, 's, U>,
    mid: &Machine<'a, 's, U>,
    after: &Machine<'a, 's, U>,
    r: Result<Step, i32>,
    min: u32,
    max: u32,
    mode: RepeatMode,
    memo: bool,
    count: nat,
    end: int,
    floor: int,
)
    requires
        xg_carry(at, mid, memo, rep_want(min, max, mode), min as nat, count, end, floor),
        mid.tail_moved(after, r, at.pc as int, count, end, floor, min, max, mode, memo),
    ensures
        at.nrep_stepped(after, r, Inst::RepeatOne { min, max, mode }, memo),
{
    reveal(Machine::nrep_stepped);
    reveal(xg_carry);
    if r is Ok && !memo && nl_vm(*at.prog, at.pc as int) {
        reveal(Machine::tail_moved);
        reveal(Machine::nrep_moved);
        reveal(nl_ran);
    }
}

/// A greedy `\R` repeat's give-back: `Machine::item_back`'s answer for
/// `\R` (`give_back_n`, never an error) is the state model's step onto the
/// frame, [`nrep_back`]'s, with the frame kept while above its floor (the
/// twin of `exec::lemma_xback_greedy`).
pub(crate) proof fn lemma_nback_greedy<U: CodeUnit>(prog: Program<U>, s: Seq<U>, pc: int, pos: int, floor: int, r: Result<usize, i32>)
    requires
        nl_vm(prog, pc),
        prog.insts@[pc] matches Inst::RepeatOne { mode, .. } && mode == RepeatMode::Greedy,
        floor < pos,
        r is Ok && give_back_n(prog, s, Inst::AnyNewline, pos, floor) == Some(r->Ok_0 as int),
    ensures
        nrep_back(prog, s, pc, pos, floor) == RepNext::Go(
            r->Ok_0 as int,
            if r->Ok_0 > floor {
                Some(Choice::Rep(pc, r->Ok_0 as int, floor))
            } else {
                None
            },
        ),
{
}

/// A lazy `\R` repeat's next `\R`: `Machine::repeat_newline_at`'s answer
/// at the frame's end `pos` (`Machine::nl_item_ok`) is the state model's
/// step onto the frame, [`nrep_back`]'s: a failure where no `\R` starts,
/// else on at its end with the frame kept while counts are left (the twin
/// of `exec::lemma_xback_lazy`).
pub(crate) proof fn lemma_nback_lazy<'a, 's, U: CodeUnit>(
    m: &Machine<'a, 's, U>,
    after: &Machine<'a, 's, U>,
    pc: int,
    pos: usize,
    aux: usize,
    r: Result<Option<usize>, i32>,
)
    requires
        nl_vm(*m.prog, pc),
        m.prog.insts@[pc] matches Inst::RepeatOne { mode, .. } && mode == RepeatMode::Lazy,
        aux >= 1,
        m.nl_item_ok(after, pos, r),
    ensures
        r is Ok,
        r->Ok_0 is None ==> nrep_back(*m.prog, m.input.subject@, pc, pos as int, aux as int) == RepNext::Fail,
        r->Ok_0 matches Some(e) ==> {
            let more: int = if aux == usize::MAX {
                aux as int
            } else {
                aux - 1
            };
            nrep_back(*m.prog, m.input.subject@, pc, pos as int, aux as int) == RepNext::Go(
                e as int,
                if more > 0 {
                    Some(Choice::Rep(pc, e as int, more))
                } else {
                    None
                },
            )
        },
{
    reveal(Machine::nl_item_ok);
}

} // verus!
