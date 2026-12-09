//! VS-scs (#1851): [`look_scan`], a `(*scan_substring:)` assertion's
//! `LookStart`, and what it does in the state model's terms
//! ([`scs_started`]). A child module of `assert`, so that it calls its
//! private steps and lemmas as they are; [`look_scan`] and
//! [`scanned_group`] moved here from `assert.rs` unchanged but for their
//! contracts and proof.
#[allow(unused_imports)]
use super::*;
#[cfg(verus_keep_ghost)]
use crate::vm::exec::ExecFlags;
#[cfg(verus_keep_ghost)]
use crate::vm::spec::{AttemptView, ChoiceC, Config};
#[cfg(verus_keep_ghost)]
use crate::vm::spec_scs::{cut_scs, rs_pc, rs_view, scs_at, scs_list, scs_span, scs_span_at};
#[cfg(verus_keep_ghost)]
use vstd::layout::size_of as spec_size_of;
#[allow(unused_imports)]
use vstd::prelude::*;

verus! {

/// [`Subject::bits`] of a view with `NOTEOL` `noteol` that is a scanned
/// group's or not (`in_scs`): the bits a restore frame's `aux` holds above
/// [`SCS`], as `spec_scs::rs_pc` holds them below -2.
pub(crate) open spec fn rs_bits(noteol: bool, in_scs: bool) -> usize {
    ((if noteol {
        1int
    } else {
        0int
    }) + (if in_scs {
        2int
    } else {
        0int
    })) as usize
}

/// What a scan-substring assertion's `LookStart` does from `a` once its
/// list has the set group from `from` to `to` (VS-scs), as
/// `spec_scs::scs_step` says: it pushes the open frame
/// ([`look_opened`]'s) and the restore frame of the view it leaves, at
/// the subject's length with that view's bits (`spec_scs::restore_mark`),
/// and goes on at `from` over the view cut at `to`
/// (`spec_scs::cut_scs`), within three steps' worth.
pub(crate) open spec fn scs_opened<'a, 's, U: CodeUnit>(a: &Machine<'a, 's, U>, b: &Machine<'a, 's, U>, from: int, to: int) -> bool {
    let f = Frame::Group { kind: GroupKind::Look, pc: a.pc as u32, pos: a.pos, trail: a.state.trail@.len() as usize, aux: OPEN };
    let g = Frame::Group {
        kind: GroupKind::Look,
        pc: a.pc as u32,
        pos: a.input.subject@.len() as usize,
        trail: b.state.trail@.len() as usize,
        aux: (SCS + rs_bits(a.input.flags.noteol, a.in_scs)) as usize,
    };
    &&& a.pc <= u32::MAX
    &&& b.prog == a.prog
    &&& b.whole == a.whole
    &&& b.floor == a.floor
    &&& b.true_end_extra == a.true_end_extra
    &&& b.in_scs
    &&& b.input.subject@ == a.whole@.subrange(0, to)
    &&& b.input.flags == (ExecFlags { noteol: false, ..a.input.flags })
    &&& b.input.start_offset == a.input.start_offset
    &&& b.input.at == a.input.at
    &&& b.same_ext(a)
    &&& b.config() == moved(a.config(), a.pc as int, from)
    &&& b.state.stack@ == a.state.stack@.push(f).push(g)
    &&& b.pos == from
    &&& b.within(a, 3)
    &&& view_c(b) == cut_scs(view_c(a), to)
    &&& marks_sorted(a.state.stack@, a.state.trail@.len() as int) ==> {
        &&& snaps(b.state.stack@, b.state.trail@, b.config()) == snaps(a.state.stack@, a.state.trail@, a.config()).push(
            ChoiceC::Mark(a.config(), crate::vm::spec::MarkKind::Look),
        ).push(crate::vm::spec_scs::restore_mark(a.config(), a.input.subject@.len() as int, a.input.flags.noteol, a.in_scs))
        &&& marks_sorted(b.state.stack@, b.state.trail@.len() as int)
    }
}

/// What the `LookStart` at `a.pc` of a scan-substring assertion
/// (`spec_scs::scs_at`) does from `a` (VS-scs), as `spec_scs::scs_step`
/// says, for three steps' fuel: with no group of its list set, it fails at
/// once, nothing charged; with one, from `from` to `to`, inside the
/// attempt and above the floor, it opens the assertion as [`scs_opened`]
/// says. It errs anywhere else (`spec_scs::scs_step` is `Stuck` there),
/// and a limit error is one two steps account for. Opaque, so that the
/// other steps' proofs do not carry it.
#[verifier::opaque]
pub(crate) open spec fn scs_started<'a, 's, U: CodeUnit>(a: &Machine<'a, 's, U>, b: &Machine<'a, 's, U>, r: Result<Step, i32>) -> bool {
    &&& r matches Err(e) ==> (limit_code(e) ==> a.over(e, 2))
    &&& r is Ok ==> match scs_span_at(*a.prog, a.config()) {
        Some(Some((from, to))) => {
            &&& r == Ok::<Step, i32>(Step::Next)
            &&& a.floor <= from <= to <= a.attempt_end()
            &&& to <= a.whole@.len()
            &&& scs_opened(a, b, from, to)
        },
        Some(None) => {
            &&& r == Ok::<Step, i32>(Step::Fail)
            &&& look1_kept(a, b)
            &&& b.step_charged_np(a)
        },
        None => false,
    }
}

/// [`Machine::over`] grows with the steps it allows.
proof fn lemma_over_mono<'a, 's, U: CodeUnit>(m: &Machine<'a, 's, U>, e: i32, n: int, k: int)
    requires
        m.over(e, n),
        0 <= n <= k,
    ensures
        m.over(e, k),
{
    let w = spec_size_of::<Frame>() + 2 * spec_size_of::<Undo>();
    assert(w * (n + 1) <= w * (k + 1)) by (nonlinear_arith)
        requires
            0 <= n <= k,
            0 <= w,
    ;
}

/// [`look_scan`]'s snapshots (VS-scs): from `a`, the open frame `f`
/// (`look_opened`'s, to `o`) and the restore frame `g` pushed, with the
/// position moved, are the state model's mark and restore marker pushed.
proof fn lemma_scs_open_snaps<'a, 's, U: CodeUnit>(a: &Machine<'a, 's, U>, o: &Machine<'a, 's, U>, b: &Machine<'a, 's, U>, aux: usize)
    requires
        o.config() == moved(a.config(), a.pc as int, o.pos as int),
        o.pos == a.pos,
        o.input == a.input,
        o.in_scs == a.in_scs,
        marks_sorted(a.state.stack@, a.state.trail@.len() as int) ==> {
            &&& snaps(o.state.stack@, o.state.trail@, o.config()) == snaps(a.state.stack@, a.state.trail@, a.config()).push(
                lift_frame(
                    Frame::Group { kind: GroupKind::Look, pc: a.pc as u32, pos: a.pos, trail: a.state.trail@.len() as usize, aux: OPEN },
                    a.config(),
                ),
            )
            &&& marks_sorted(o.state.stack@, o.state.trail@.len() as int)
        },
        a.pc <= u32::MAX,
        aux == SCS + rs_bits(a.input.flags.noteol, a.in_scs),
        b.state.stack@ == o.state.stack@.push(
            Frame::Group {
                kind: GroupKind::Look,
                pc: a.pc as u32,
                pos: o.input.subject@.len() as usize,
                trail: o.state.trail@.len() as usize,
                aux,
            },
        ),
        b.state.trail@ == o.state.trail@,
        same_state(b.config(), o.config()),
    ensures
        marks_sorted(a.stack_view(), a.trail_view().len() as int) ==> {
            &&& snaps(b.stack_view(), b.trail_view(), b.config()) == snaps(a.stack_view(), a.trail_view(), a.config()).push(
                ChoiceC::Mark(a.config(), crate::vm::spec::MarkKind::Look),
            ).push(crate::vm::spec_scs::restore_mark(a.config(), a.input.subject@.len() as int, a.input.flags.noteol, a.in_scs))
            &&& marks_sorted(b.stack_view(), b.trail_view().len() as int)
        },
{
    if marks_sorted(a.state.stack@, a.state.trail@.len() as int) {
        let g = Frame::Group {
            kind: GroupKind::Look,
            pc: a.pc as u32,
            pos: o.input.subject@.len() as usize,
            trail: o.state.trail@.len() as usize,
            aux,
        };
        vstd::std_specs::vec::axiom_spec_len(&o.state.trail);
        assert(vstd::slice::spec_slice_len(o.input.subject) == o.input.subject@.len());
        assert(snap_mark(g) == Some(o.state.trail@.len() as int));
        lemma_snaps_push(o.state.stack@, o.state.trail@, o.config(), g);
        lemma_snaps_state(b.state.stack@, b.state.trail@, b.config(), o.config());
        assert(a.config() == moved(a.config(), a.pc as int, a.pos as int));
        assert(lift_frame(g, o.config()) == crate::vm::spec_scs::restore_mark(
            a.config(),
            a.input.subject@.len() as int,
            a.input.flags.noteol,
            a.in_scs,
        ));
    }
}

/// [`look_scan`]'s last step, apart so that its prover does not carry
/// [`scs_opened`] (VS-scs): from `a`, the open frame pushed (`o`,
/// `look_opened`'s), the restore frame pushed (`p`), and the view cut at
/// `to` with the position at `from` (`b`).
proof fn lemma_scan_opened<'a, 's, U: CodeUnit>(
    a: &Machine<'a, 's, U>,
    o: &Machine<'a, 's, U>,
    p: &Machine<'a, 's, U>,
    b: &Machine<'a, 's, U>,
    aux: usize,
    from: int,
    to: int,
)
    requires
        a.pc <= u32::MAX,
        o.config() == moved(a.config(), a.pc as int, o.pos as int),
        o.pos == a.pos,
        group_kept(a, o),
        o.same_ext(a),
        o.state.stack@ == a.state.stack@.push(
            Frame::Group { kind: GroupKind::Look, pc: a.pc as u32, pos: a.pos, trail: a.state.trail@.len() as usize, aux: OPEN },
        ),
        o.within(a, 2),
        marks_sorted(a.state.stack@, a.state.trail@.len() as int) ==> {
            &&& snaps(o.state.stack@, o.state.trail@, o.config()) == snaps(a.state.stack@, a.state.trail@, a.config()).push(
                lift_frame(
                    Frame::Group { kind: GroupKind::Look, pc: a.pc as u32, pos: a.pos, trail: a.state.trail@.len() as usize, aux: OPEN },
                    a.config(),
                ),
            )
            &&& marks_sorted(o.state.stack@, o.state.trail@.len() as int)
        },
        aux == SCS + rs_bits(a.input.flags.noteol, a.in_scs),
        p.state.stack@ == o.state.stack@.push(
            Frame::Group {
                kind: GroupKind::Look,
                pc: a.pc as u32,
                pos: o.input.subject@.len() as usize,
                trail: o.state.trail@.len() as usize,
                aux,
            },
        ),
        *p.budget == *o.budget,
        p.pc == o.pc,
        p.input == o.input,
        p.state.trail@ == o.state.trail@,
        p.state.slots@ == o.state.slots@ && p.state.regs@ == o.state.regs@ && p.state.start == o.state.start
            && p.state.mark == o.state.mark,
        p.core_need() == o.core_need() + spec_size_of::<Frame>(),
        p.same_ext(o),
        p.prog == o.prog && p.whole == o.whole && p.floor == o.floor && p.true_end_extra == o.true_end_extra,
        *b.state == *p.state,
        *b.budget == *p.budget,
        b.pc == p.pc,
        b.prog == p.prog && b.whole == p.whole && b.floor == p.floor && b.true_end_extra == p.true_end_extra,
        b.input.subject@ == a.whole@.subrange(0, to),
        b.input.flags == (ExecFlags { noteol: false, ..p.input.flags }),
        b.input.start_offset == p.input.start_offset,
        b.input.at == p.input.at,
        b.in_scs,
        b.pos == from,
        b.core_need() == p.core_need(),
        0 <= from <= to <= a.whole@.len(),
    ensures
        scs_opened(a, b, from, to),
{
    assert(b.within(a, 3)) by {
        let w = spec_size_of::<Frame>() + 2 * spec_size_of::<Undo>();
        assert(w * 3 == w * 2 + w) by (nonlinear_arith);
    }
    assert(o.config().regs == a.config().regs);
    assert(o.config().slots == a.config().slots);
    assert(b.config().regs =~= a.config().regs);
    assert(b.config().slots =~= a.config().slots);
    assert(b.config() =~= moved(a.config(), a.pc as int, from));
    assert(view_c(b) =~= cut_scs(view_c(a), to));
    assert(same_state(b.config(), o.config()));
    lemma_scs_open_snaps(a, o, b, aux);
}

/// [`look_start`] for a scan-substring assertion: its body runs over the
/// group's substring.
#[verifier::spinoff_prover]
pub(super) fn look_scan<U: CodeUnit>(m: &mut Machine<'_, '_, U>, a: &Assertion, pc: usize, orig: usize, list: u32) -> (r: Result<Step, i32>)
    requires
        old(m).window(),
        (old(m).pc as int) < old(m).prog.insts@.len(),
        is_assertion(*a, old(m).prog.insts@[old(m).pc as int]),
        old(m).cur_wt(),
        old(m).covered() ==> !excluded(old(m).prog.insts@[old(m).pc as int]),
        pc == old(m).pc && orig == old(m).pos,
        a.look.kind == (LookKind::ScanSubstring { list }),
    ensures
        r is Ok ==> final(m).step_rr(old(m)),
        r matches Ok(s) ==> final(m).step_wt(old(m), old(m).prog.insts@[old(m).pc as int], s),
        // VS-scs: as the state model says.
        scs_at(*old(m).prog, old(m).pc as int) ==> scs_started(old(m), final(m), r),
{
    proof {
        if old(m).covered() {
            lemma_wt_closed(old(m).prog);
        }
        reveal(Machine::step_wt);
        reveal(crate::vm::witness::frame_wt);
        reveal(crate::vm::witness::edge);
        reveal(scs_started);
    }
    let ghost m0 = *m;
    // (`let Some((from, to)) = scanned_group(m, list)? else`.)
    let (from, to) = match scanned_group(m, list)? {
        Some(span) => span,
        None => {
            let r = Ok(to_step(verdict(m, a, false, orig)?));
            proof {
                if scs_at(*m0.prog, m0.pc as int) {
                    assert(scs_list(*m0.prog, m0.pc as int) == list as int);
                    assert(m.config() == m0.config());
                    reveal(Machine::snaps_kept);
                }
            }
            return r;
        },
    };
    proof {
        if scs_at(*m0.prog, m0.pc as int) {
            assert(scs_list(*m0.prog, m0.pc as int) == list as int);
            assert(scs_span_at(*m0.prog, m0.config()) == Some(Some((from as int, to as int))));
        }
    }
    let ghost m1a = *m;
    let ro = open(m, a, pc, orig);
    proof {
        if scs_at(*m0.prog, m0.pc as int) {
            if let Err(e) = ro {
                if limit_code(e) {
                    lemma_over_mono(&m0, e, 1, 2);
                }
            }
        }
    }
    ro?;
    proof {
        if scs_at(*m0.prog, m0.pc as int) {
            reveal(look_opened);
            assert(!(a.look.atomic || a.look.negated || a.cond_no is Some));
            assert(look_opened(&m0, &*m, pc as int, orig as int));
            assert(m0.pc <= u32::MAX);
            assert(m.config().regs == m0.config().regs);
            assert(m.config().slots == m0.config().slots);
            let f = Frame::Group { kind: GroupKind::Look, pc: m0.pc as u32, pos: m0.pos, trail: m0.state.trail@.len() as usize, aux: OPEN };
            assert(m.state.stack@ == m0.state.stack@.push(f));
            assert(m.same_ext(&m0));
            assert(group_kept(&m0, &*m));
            assert(m.config() == moved(m0.config(), m0.pc as int, m.pos as int));
            assert(marks_sorted(m0.state.stack@, m0.state.trail@.len() as int) ==> {
                &&& snaps(m.state.stack@, m.state.trail@, m.config()) == snaps(m0.state.stack@, m0.state.trail@, m0.config()).push(
                    lift_frame(f, m0.config()),
                )
                &&& marks_sorted(m.state.stack@, m.state.trail@.len() as int)
            });
        }
    }
    let ghost m1 = *m;
    let aux = SCS + Subject::current(m).bits();
    let ghost before = *m;
    let rp = m.push_group_state(GroupKind::Look, pc, m.input.subject.len(), aux);
    proof {
        if scs_at(*m0.prog, m0.pc as int) {
            if let Err(e) = rp {
                if limit_code(e) {
                    assert(m0.over(e, 2)) by {
                        let w = spec_size_of::<Frame>() + 2 * spec_size_of::<Undo>();
                        assert(w * 3 == w * 2 + w) by (nonlinear_arith);
                    }
                }
            }
        }
    }
    rp?;
    let ghost mp = *m;
    proof {
        lemma_push_uncharged(before.state.stack@, pc, before.input.subject@.len() as usize, before.state.trail@.len() as usize, aux);
    }
    // The scanned group lies in the attempt (SW1), and starts at or above
    // the floor (SW2).
    if to > m.window_end() || from < m.floor {
        return Err(INTERNAL);
    }
    m.input.subject = prefix(m.whole, to).ok_or(INTERNAL)?;
    m.input.flags.noteol = false;
    m.in_scs = true;
    m.pos = from;
    proof {
        if scs_at(*m0.prog, m0.pc as int) {
            lemma_scan_opened(&m0, &m1, &mp, &*m, aux, from as int, to as int);
        }
    }
    Ok(Step::Next)
}

/// The span `(*scan_substring:)` scans: the first set group in the list.
/// `None` (the assertion is false) if no group is set.
fn scanned_group<U: CodeUnit>(m: &Machine<'_, '_, U>, list: u32) -> (r: Result<Option<(usize, usize)>, i32>)
    ensures
        r matches Ok(Some((s, e))) ==> s <= e <= m.whole@.len(),
        r matches Err(e) ==> !limit_code(e),
        // VS-scs: the span `spec_scs::scs_span` finds.
        r matches Ok(x) ==> (list as int) < m.prog.lists@.len() && scs_span(m.config().slots, m.prog.lists@[list as int]@, 0)
            == Some(
            match x {
                Some((s, e)) => Some((s as int, e as int)),
                None => None::<(int, int)>,
            },
        ),
{
    let groups = group_list(m, list)?;
    let ghost slots = m.config().slots;
    // (A `for &g in group_list(m, list)?` loop.)
    let mut k: usize = 0;
    while k < groups.len()
        invariant
            k <= groups@.len(),
            groups@ == m.prog.lists@[list as int]@,
            (list as int) < m.prog.lists@.len(),
            slots == m.config().slots,
            scs_span(slots, groups@, 0) == scs_span(slots, groups@, k as int),
        decreases groups@.len() - k,
    {
        proof {
            lemma_ref_span(m, groups@[k as int] as int);
        }
        if let Some((s, e)) = group_span(m, groups[k])? {
            if s > e || e > m.whole.len() {
                return Err(INTERNAL);
            }
            return Ok(Some((s, e)));
        }
        k += 1;
    }
    Ok(None)
}

/// `spec_scs::scs_at` of a `spec_scs::scs_prog` program, opaque (VS-scs):
/// what [`look_end`] knows of the topmost lookaround's frame when it is a
/// scan_substring's, as [`n_top`] says of a non-atomic lookaround's.
#[verifier::opaque]
pub(crate) open spec fn s_top<U>(prog: Program<U>, pc: int) -> bool {
    crate::vm::spec_scs::scs_at(prog, pc) && crate::vm::spec_scs::scs_prog(prog)
}

/// What [`s_top`] says of the `LookStart` at `pc` (VS-scs).
pub(crate) proof fn lemma_s_top<U>(prog: Program<U>, pc: int)
    requires
        s_top(prog, pc),
    ensures
        crate::vm::spec_scs::scs_prog(prog),
        crate::vm::spec_scs::scs_at(prog, pc),
        !crate::vm::spec_napl::napl_prog(prog),
        !look_gc_at(prog, pc),
        prog.insts@[pc] matches Inst::LookStart { look, cond_no, .. } && !look.atomic && !look.negated && cond_no is None
            && look.kind is ScanSubstring,
{
    reveal(s_top);
    crate::vm::spec_scs::lemma_scs_prog(prog);
    crate::vm::spec_scs::lemma_scs_apart(prog, pc);
    crate::vm::spec_napl::lemma_no_napl_prog(prog);
}

/// What backtracking onto a scan-substring restore frame with `pos` and
/// `aux` does from `a` (VS-scs), as `spec_scs::back_view` says of the
/// restore marker it stands for: it puts back the view the frame holds,
/// the subject of length `pos` with the `NOTEOL` and the scanned group's
/// bit of `aux` ([`rs_bits`]), and keeps everything else. Opaque, so that
/// [`backtrack`]'s other arms do not carry it.
#[verifier::opaque]
pub(crate) open spec fn scs_restored<'a, 's, U: CodeUnit>(a: &Machine<'a, 's, U>, b: &Machine<'a, 's, U>, pos: int, aux: usize) -> bool {
    let x = aux - SCS;
    let noteol = x == 1 || x == 3;
    let in_scs = x >= 2;
    &&& b.prog == a.prog
    &&& *b.state == *a.state
    &&& *b.budget == *a.budget
    &&& b.pushed == a.pushed
    &&& b.pc == a.pc
    &&& b.pos == a.pos
    &&& b.whole == a.whole
    &&& b.floor == a.floor
    &&& b.true_end_extra == a.true_end_extra
    &&& b.input.subject@ == a.whole@.subrange(0, pos)
    &&& b.input.flags == (ExecFlags { noteol, ..a.input.flags })
    &&& b.input.start_offset == a.input.start_offset
    &&& b.input.at == a.input.at
    &&& b.in_scs == in_scs
    &&& view_c(b) == rs_view(view_c(a), Config { pc: rs_pc(noteol, in_scs), pos, ..a.config() })
}

/// [`backtrack`]'s restore arm does what [`scs_restored`] says: from `a`,
/// [`restore_subject`] with the frame's `pos` and the [`Subject`] its
/// `aux` holds left `b`.
pub(super) proof fn lemma_scs_restored<'a, 's, U: CodeUnit>(a: &Machine<'a, 's, U>, b: &Machine<'a, 's, U>, pos: usize, aux: usize, subject: Subject)
    requires
        a.window(),
        scs_frame(aux),
        scs_restores(aux, pos, a.attempt_end()),
        rs_bits(subject.noteol, subject.in_scs) == aux - SCS,
        b.same_run(a),
        b.pos == a.pos,
        b.input.subject@ == a.whole@.subrange(0, pos as int),
        b.input.flags == (ExecFlags { noteol: subject.noteol, ..a.input.flags }),
        b.input.start_offset == a.input.start_offset,
        b.in_scs == subject.in_scs,
        *b.state == *a.state,
    ensures
        scs_restored(a, b, pos as int, aux),
{
    reveal(scs_restored);
    let x = aux - SCS;
    assert(subject.noteol == (x == 1 || x == 3));
    assert(subject.in_scs == (x >= 2));
    assert(pos <= a.whole@.len());
    let c = Config { pc: rs_pc(subject.noteol, subject.in_scs), pos: pos as int, ..a.config() };
    // The whole subject's length fits a `usize`, so the true end outside a
    // scanned group is the whole subject's (`Machine::true_end_spec`).
    assert(vstd::slice::spec_slice_len(a.whole) == a.whole@.len());
    assert(view_c(b) =~= rs_view(view_c(a), c));
}

/// What [`reclose_scs`] does from `a` (VS-scs): the restore frame of the
/// scanned view (at `scanned_end`, `aux` `SCS + 2`: `NOTEOL` off, a scanned
/// group's) and the closed frame pushed, each marking the trail as it was,
/// over a state the state model reads as it was, within two steps' worth;
/// over frames whose marks are in order, the state model's restore marker
/// and closed marker pushed (`spec_scs::restore_mark`,
/// `spec_napl::closed_mark`).
pub(crate) open spec fn reclosed_scs<'a, 's, U: CodeUnit>(
    a: &Machine<'a, 's, U>,
    b: &Machine<'a, 's, U>,
    start: usize,
    i: usize,
    scanned_end: usize,
) -> bool {
    let t = a.state.trail@.len() as usize;
    &&& b.state.stack@ == a.state.stack@.push(
        Frame::Group { kind: GroupKind::Look, pc: start as u32, pos: scanned_end, trail: t, aux: (SCS + 2) as usize },
    ).push(Frame::Group { kind: GroupKind::Look, pc: start as u32, pos: i, trail: t, aux: CLOSED })
    &&& group_kept(a, b) && b.same_ext(a) && same_state(b.config(), a.config())
    &&& b.within(a, 2)
    &&& b.pushed == 1
    &&& marks_sorted(a.state.stack@, a.state.trail@.len() as int) ==> snaps(b.state.stack@, b.state.trail@, b.config()) == snaps(
        a.state.stack@,
        a.state.trail@,
        a.config(),
    ).push(crate::vm::spec_scs::restore_mark(a.config(), scanned_end as int, false, true)).push(
        crate::vm::spec_napl::closed_mark(a.config(), i as int),
    ) && marks_sorted(b.state.stack@, b.state.trail@.len() as int)
}

/// What [`look_end`] did from `a`, the machine at a scan-substring
/// assertion's `LookEnd` whose open frame is `i`, to `u`, before the end
/// was recorded (VS-scs): its body's writes kept and the outer view put
/// back from the restore frame above the open frame, with `NOTEOL` off
/// (#153).
#[verifier::prophetic]
pub(crate) open spec fn scs_put_back<'a, 's, U: CodeUnit>(a: &Machine<'a, 's, U>, u: &Machine<'a, 's, U>, i: int) -> bool {
    &&& 0 <= i && i + 1 < a.state.stack@.len()
    &&& a.state.stack@[i + 1] matches Frame::Group { kind, pos: len, aux, .. } && kind == GroupKind::Look && scs_frame(aux)
        && u.input.subject@ == a.whole@.subrange(0, len as int) && u.in_scs == (aux >= SCS + 2)
    &&& u.input.flags == (ExecFlags { noteol: false, ..a.input.flags })
    &&& u.input.start_offset == a.input.start_offset
    &&& *u.state == *a.state
    &&& u.same_run(a)
    &&& u.pos == a.pos
}

/// What a scan-substring assertion's `LookEnd` does from `a` (VS-scs), as
/// `spec_scs::scs_step` says, for two steps' fuel: over the frame `i` the
/// end finds, the open frame of a `spec_scs::scs_at` lookaround ([`s_top`])
/// this `LookEnd` ends, with the restore frame above it, it keeps the
/// stack, pushes the restore frame of the scanned view and the closed
/// frame ([`reclosed_scs`]), and goes on past the `LookEnd` at the
/// assertion's start, the state kept, over the view the restore frame
/// above the open frame holds with `NOTEOL` off (#153). Opaque, so that
/// the other steps' proofs do not carry it.
#[verifier::opaque]
pub(crate) open spec fn scs_ended<'a, 's, U: CodeUnit>(a: &Machine<'a, 's, U>, b: &Machine<'a, 's, U>, r: Result<Step, i32>) -> bool {
    r is Ok ==> exists|i: int|
        #[trigger] top_group(a.state.stack@, i, true) && match a.state.stack@[i] {
            Frame::Group { pc, pos, .. } => {
                &&& s_top(*a.prog, pc as int)
                &&& a.prog.insts@[pc as int]->end == a.pc
                &&& i + 1 < a.state.stack@.len()
                &&& a.state.stack@[i + 1] matches Frame::Group { kind, pos: len, aux, .. } && kind == GroupKind::Look && scs_frame(
                    aux,
                ) && view_c(b) == (AttemptView {
                    noteol: false,
                    ..rs_view(
                        view_c(a),
                        Config { pc: rs_pc(aux == SCS + 1 || aux == SCS + 3, aux >= SCS + 2), pos: len as int, ..a.config() },
                    )
                })
                &&& b.prog == a.prog
                &&& b.whole == a.whole
                &&& b.floor == a.floor
                &&& b.true_end_extra == a.true_end_extra
                &&& b.input.at == a.input.at
                &&& b.same_ext(a)
                &&& b.pc == a.pc
                &&& b.pos == pos
                &&& b.state.stack@ == a.state.stack@.push(
                    Frame::Group {
                        kind: GroupKind::Look,
                        pc,
                        pos: a.input.subject@.len() as usize,
                        trail: a.state.trail@.len() as usize,
                        aux: (SCS + 2) as usize,
                    },
                ).push(Frame::Group { kind: GroupKind::Look, pc, pos: i as usize, trail: a.state.trail@.len() as usize, aux: CLOSED })
                &&& b.within(a, 2)
                &&& b.pushed == 1
                &&& r == Ok::<Step, i32>(Step::Goto((a.pc + 1) as usize))
                &&& same_state(b.config(), a.config())
                &&& marks_sorted(a.state.stack@, a.state.trail@.len() as int) ==> {
                    &&& snaps(b.state.stack@, b.state.trail@, b.config()) == snaps(
                        a.state.stack@,
                        a.state.trail@,
                        a.config(),
                    ).push(crate::vm::spec_scs::restore_mark(a.config(), a.input.subject@.len() as int, false, true)).push(
                        crate::vm::spec_napl::closed_mark(a.config(), i),
                    )
                    &&& marks_sorted(b.state.stack@, b.state.trail@.len() as int)
                }
            },
            _ => false,
        }
}

/// A limit error `e` of a scan-substring assertion's `LookEnd` from `a`
/// (VS-scs): one its two pushes account for, in a `spec_scs::scs_prog`
/// program, at a `LookEnd` that is no group lookaround's
/// (`spec_scs::g_end`, #2108), as [`look_end_g`]'s error clause reads it
/// besides [`hit_g`].
pub(crate) open spec fn scs_hit<'a, 's, U: CodeUnit>(a: &Machine<'a, 's, U>, e: i32) -> bool {
    crate::vm::spec_scs::scs_prog(*a.prog) && !crate::vm::spec_scs::g_end(*a.prog, a.pc as int) && a.over(e, 1)
}

/// In a `spec_scs::scs_prog` program, a `LookEnd` over the frames of the
/// groups the state model runs ([`look_end_g`]) that is no positive group
/// lookaround's (`spec_scs::g_end`, #2108 item 2) ends a scan_substring
/// (VS-scs): the program has no other lookaround or condition the other
/// ends name. Its charges and its jump, as [`scs_ended`] says.
pub(crate) proof fn lemma_scs_prog_end<'a, 's, U: CodeUnit>(a: &Machine<'a, 's, U>, b: &Machine<'a, 's, U>, r: Result<Step, i32>)
    requires
        crate::vm::spec_scs::scs_prog(*a.prog),
        !crate::vm::spec_scs::g_end(*a.prog, a.pc as int),
        look_end_g(a, b, r),
        r is Ok,
    ensures
        scs_ended(a, b, r),
        b.within(a, 2),
        b.pushed == 1,
        r == Ok::<Step, i32>(Step::Goto((a.pc + 1) as usize)),
{
    reveal(look_end_g);
    reveal(look_ended);
    reveal(cond_ended);
    reveal(napl_ended);
    crate::vm::spec_scs::lemma_scs_prog(*a.prog);
    let s = a.state.stack@;
    if look_ended(a, b, r) {
        let i = choose|i: int| #[trigger] top_group(s, i, true) && match s[i] {
            Frame::Group { pc, .. } => look_g_at(*a.prog, pc as int),
            _ => false,
        };
        if let Frame::Group { pc, .. } = s[i] {
            // #2108: a positive group lookaround's `LookEnd` is a `g_end`.
            assert(!(look_g_at(*a.prog, pc as int) && a.prog.insts@[pc as int]->end as int == a.pc as int));
        }
    } else if cond_ended(a, b, r) {
        let i = choose|i: int| #[trigger] top_group(s, i, true) && match s[i] {
            Frame::Group { pc, .. } => look_c_at(*a.prog, pc as int),
            _ => false,
        };
        if let Frame::Group { pc, .. } = s[i] {
            assert(!look_c_at(*a.prog, pc as int));
        }
    } else if napl_ended(a, b, r) {
        let i = choose|i: int| #[trigger] top_group(s, i, true) && match s[i] {
            Frame::Group { pc, .. } => crate::vm::spec_napl::look_n_at(*a.prog, pc as int),
            _ => false,
        };
        if let Frame::Group { pc, .. } = s[i] {
            assert(!crate::vm::spec_napl::look_n_at(*a.prog, pc as int));
        }
    } else if super::vlb::vlb_ended(a, b, r) {
        // VS-vlb part 2: a variable-length lookbehind's program has no
        // scan_substring.
        reveal(super::vlb::vlb_ended);
        crate::vm::spec_vlb::lemma_vlb_prog(*a.prog);
    }
    assert(scs_ended(a, b, r));
    reveal(scs_ended);
}

/// A `LookEnd` [`scs_ended`] describes is one of a `spec_scs::scs_prog`
/// program.
pub(crate) proof fn lemma_scs_ended_prog<'a, 's, U: CodeUnit>(a: &Machine<'a, 's, U>, b: &Machine<'a, 's, U>, r: Result<Step, i32>)
    requires
        scs_ended(a, b, r),
        r is Ok,
    ensures
        crate::vm::spec_scs::scs_prog(*a.prog),
        // #2108: and it is no group lookaround's.
        !crate::vm::spec_scs::g_end(*a.prog, a.pc as int),
{
    reveal(scs_ended);
    reveal(s_top);
    let i = choose|i: int| #[trigger] top_group(a.state.stack@, i, true) && match a.state.stack@[i] {
        Frame::Group { pc, pos, .. } => s_top(*a.prog, pc as int) && a.prog.insts@[pc as int]->end == a.pc,
        _ => false,
    };
    if let Frame::Group { pc, .. } = a.state.stack@[i] {
        if crate::vm::spec_scs::g_end(*a.prog, a.pc as int) {
            crate::vm::spec_scs::lemma_scs_prog(*a.prog);
            crate::vm::spec_scs::lemma_g_end_not_scs(*a.prog, pc as int, a.pc as int);
        }
    }
}

/// [`close_non_atomic`]'s steps for a scan-substring assertion (VS-scs),
/// from `a` (at the `LookEnd`): `u` with the outer view put back
/// ([`scs_put_back`]), `n` once the end is recorded as inspected, `c` once
/// charged nothing (the scan walked no frame), `d` with the frames pushed
/// ([`reclosed_scs`]), and `b` back where it started.
pub(super) proof fn lemma_scs_ended<'a, 's, U: CodeUnit>(
    a: &Machine<'a, 's, U>,
    u: &Machine<'a, 's, U>,
    n: &Machine<'a, 's, U>,
    c: &Machine<'a, 's, U>,
    d: &Machine<'a, 's, U>,
    b: &Machine<'a, 's, U>,
    i: int,
    pc: u32,
    orig: usize,
)
    requires
        a.window(),
        top_group(a.state.stack@, i, true),
        a.state.stack@[i] matches Frame::Group { pc: p, pos: q, .. } && p == pc && q == orig,
        s_top(*a.prog, pc as int),
        a.prog.insts@[pc as int] matches Inst::LookStart { end, .. } && end == a.pc,
        scs_put_back(a, u, i),
        n.kept_cfg(u),
        n.same_run(u),
        n.same_vecs(u),
        n.input == u.input,
        n.pos == u.pos,
        *c.state == *n.state,
        c.in_scs == n.in_scs,
        c.prog == n.prog,
        c.budget.same_limits(n.budget),
        c.budget.spec_match_calls() == n.budget.spec_match_calls(),
        c.pc == n.pc,
        c.pushed == n.pushed,
        c.input == n.input,
        c.pos == n.pos,
        c.kept_window(n),
        reclosed_scs(c, d, pc as usize, i as usize, a.input.subject@.len() as usize),
        d.prog == c.prog && d.pc == c.pc && d.input == c.input && d.pos == c.pos,
        d.kept_window(c),
        b.same_run_any(d),
        b.pos == orig,
        b.input == d.input,
        *b.state == *d.state,
        b.in_scs == d.in_scs,
    ensures
        scs_ended(a, b, Ok::<Step, i32>(Step::Goto((a.pc + 1) as usize))),
{
    reveal(scs_ended);
    lemma_top_group(a.state.stack@, i, true);
    let s = a.state.stack@;
    assert(u.config().regs =~= a.config().regs);
    assert(u.config().slots =~= a.config().slots);
    assert(n.config().regs =~= u.config().regs);
    assert(n.config().slots =~= u.config().slots);
    assert(c.config() == a.config());
    assert(b.config().regs =~= d.config().regs);
    assert(b.config().slots =~= d.config().slots);
    assert(same_state(b.config(), a.config()));
    assert(c.state.trail@ == a.state.trail@);
    assert(c.core_need() == a.core_need());
    assert(b.core_need() == d.core_need());
    if let Frame::Group { pos: len, aux, .. } = s[i + 1] {
        assert(len <= a.attempt_end()) by {
            lemma_frame_floor(a, i + 1);
        }
        assert(vstd::slice::spec_slice_len(a.whole) == a.whole@.len());
        assert(view_c(b) =~= (AttemptView {
            noteol: false,
            ..rs_view(view_c(a), Config { pc: rs_pc(aux == SCS + 1 || aux == SCS + 3, aux >= SCS + 2), pos: len as int, ..a.config() })
        }));
    }
    vstd::std_specs::vec::axiom_spec_len(&a.state.stack);
    assert((i as usize) as int == i);
    if marks_sorted(s, a.state.trail@.len() as int) {
        lemma_snaps_state(b.state.stack@, b.state.trail@, b.config(), d.config());
        assert(crate::vm::spec_napl::closed_mark(c.config(), i) == crate::vm::spec_napl::closed_mark(a.config(), i));
    }
    assert(top_group(s, i, true));
}

} // verus!
