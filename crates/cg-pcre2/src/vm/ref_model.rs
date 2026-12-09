//! An executable transcription of the state model's run (`spec::vm_run_c`,
//! verus/theorems/VS3.md and VS8.md) for the instructions that programs
//! with case-sensitive backreferences use, run against the VM over
//! generated subjects (VS-ref), caseless ones outside UTF and UCP mode
//! (VS-ref-i), and caseless ones in UTF or UCP mode (VS-ref-iU). The
//! proofs say that `Machine::run` answers as `vm_run_c` for these
//! programs; this checks the transcription of the backreference step
//! (`spec::ref_next_c`) against what the VM does. `refi_census` counts
//! the caseless-backreference programs of testinput1, 2, 4 and 5 that
//! `spec::specified_cv` admits. The conditions on the capture state
//! (VS-cond, `spec::cond_next_c`) are checked the same way, and
//! `cond_census` counts the conditional-group programs it admits; so are
//! the counted groups' tests and the empty-iteration checks (VS-count,
//! `spec::count_next_c`), which `count_census` counts, and the calls and
//! returns of `spec::vm_run_cv`'s recursion arms (VS-recurse,
//! `spec::rec_open`, `spec::ret_step`), whose programs `recurse_census`
//! counts. The `(*ACCEPT)` arm (VS-accept, `spec::accept_step`,
//! `spec::accept_end`) is checked with the lookarounds the state model
//! runs as groups (`spec::look_g_at`) and under the match flags its
//! top-level end reads, and `accept_census` counts its programs.

use super::prog::{Condition, Inst, LookKind, Program, RepeatMode, Verb};
use super::{ExecFlags, Input, MatchState, Outcome};
use crate::budget::Budget;
use crate::options::{EXTRA_CASELESS_RESTRICT, EXTRA_TURKISH_CASING, MATCH_UNSET_BACKREF};
use crate::{CompileOptions, Regex};
use cg_pcre2_unicode::case;

/// `spec::Config`.
#[derive(Clone, Debug)]
struct Config {
    pc: usize,
    pos: usize,
    regs: Vec<usize>,
    slots: Vec<Option<usize>>,
    start: usize,
}

/// What a match reports: its start, its end and the slots (`spec::Found`).
type Found = (usize, usize, Vec<Option<usize>>);

/// How often each kind of backreference step was taken, so a run that
/// never reaches one does not pass for agreement.
#[derive(Default, Debug)]
struct Seen {
    /// Callout points passed with no callout function (VS-callout).
    co_go: usize,
    unset_go: usize,
    unset_fail: usize,
    set_go: usize,
    set_fail: usize,
    list: usize,
    caseless: usize,
    /// References with their own case options (VS-refc, `BackrefCaseless`).
    own: usize,
    /// Caseless steps in UTF or UCP mode that went on (VS-ref-iU).
    unicode_go: usize,
    /// Of those, ones whose two texts differ in length.
    unicode_len: usize,
    /// Conditions on the capture state that held (VS-cond).
    cond_yes: usize,
    /// Conditions on the capture state that did not.
    cond_no: usize,
    /// Of those, the ones over a duplicate name's list.
    cond_list: usize,
    /// Recursion conditions (VS-cond-R) that held and that did not.
    cond_r_yes: usize,
    cond_r_no: usize,
    /// Counted groups' tests (VS-count): below the minimum, at the
    /// maximum, and between, greedy or lazy.
    count_low: usize,
    count_max: usize,
    count_greedy: usize,
    count_lazy: usize,
    /// Empty-iteration checks that left the loop, and that went on.
    null_exit: usize,
    null_on: usize,
    /// Calls (VS-recurse), returns, returns that kept a return list's
    /// groups, called groups' ends passed over, and returns' marks
    /// backtracked onto (back into a recursion).
    rec_call: usize,
    rec_ret: usize,
    rec_kept: usize,
    rec_pass: usize,
    rec_back: usize,
    /// Returns whose caller's registers differ from the callee's, so that
    /// restoring them matters (VS-recurse-b).
    rec_regs: usize,
    /// Unnamed verbs backtracked onto (VS-verbs) whose boundary was an
    /// open call (VS-recurse-b), another boundary, or none.
    verb_call: usize,
    verb_other: usize,
    verb_none: usize,
    /// Assertion conditions (VS-look-cond) whose body matched, whose body
    /// failed (backtracked onto their mark), and lookbehinds too near
    /// the floor for their body; and of the matched ones, those whose
    /// body moved the match start (`\K`, put back).
    lc_matched: usize,
    lc_failed: usize,
    lc_short: usize,
    lc_start: usize,
    /// Unnamed verbs in a condition's body whose boundary was the
    /// condition's mark.
    lc_verb: usize,
    /// `(*ACCEPT)`s (VS-accept) that ended the match, that backtracked
    /// (an empty match `NOTEMPTY` forbids), that ended the attempt with
    /// no match (`ENDANCHORED`), that ended a lookaround (positive, and
    /// negative) or an assertion condition, and that returned from a
    /// recursion; and of the lookarounds' and conditions', those whose
    /// body moved the match start (put back).
    acc_match: usize,
    acc_empty: usize,
    acc_end: usize,
    acc_look: usize,
    acc_look_neg: usize,
    acc_cond: usize,
    acc_ret: usize,
    acc_start: usize,
    /// Script runs' checks (VS-sr): passed without reading (the start at
    /// or past the position), passed, and failed (backtracking into the
    /// body); and atomic groups' ends (the `(*asr:` form).
    sr_empty: usize,
    sr_pass: usize,
    sr_fail: usize,
    atomic_end: usize,
    /// `\X` steps (VS-X): clusters taken, those longer than their first
    /// character, and failures (backtracking); and pairs of
    /// Regional_Indicators the walk broke for an odd count before them.
    xg_go: usize,
    xg_long: usize,
    xg_fail: usize,
    xg_ri_odd: usize,
    /// `\R` steps (VS-R): newlines taken, those a CRLF, and failures
    /// (backtracking).
    nl_go: usize,
    nl_crlf: usize,
    nl_fail: usize,
    /// `\p{..}` and `\P{..}` steps (VS-prop): characters taken, characters
    /// refused (a character there that fails the test), and characters a
    /// repeat of one took.
    prop_go: usize,
    prop_fail: usize,
    prop_rep: usize,
    /// Non-atomic lookarounds (VS-napl, `spec_napl::napl_step`): bodies
    /// entered, ends that kept the stack with a closed marker pushed,
    /// lookbehinds too near the floor, and closed markers backtracked
    /// over (into the body). Of the bodies entered, those of one
    /// instruction (#1838); and atomic groups' ends whose topmost mark
    /// was a closed marker (`napl_step`'s `AtomicEnd` arm, #1838).
    napl_open: usize,
    napl_closed: usize,
    napl_short: usize,
    napl_back: usize,
    napl_one: usize,
    napl_atomic: usize,
    /// Caseless set steps (VS-cset): characters taken, characters refused,
    /// and characters a repeat of one took.
    cset_go: usize,
    cset_fail: usize,
    cset_rep: usize,
    /// Zero-length lookbehinds the state model runs as groups in UTF
    /// mode (VS-lbu): entered, and their bodies' ends reached.
    lbu_open: usize,
    lbu_end: usize,
    /// scan_substring assertions (VS-scs, `spec_scs::scs_step`): bodies
    /// entered over the scanned group, starts with no group of the list set
    /// (the assertion fails), ends that kept the stack with the outer view
    /// put back, and restore markers backtracked over.
    scs_open: usize,
    scs_none: usize,
    scs_closed: usize,
    scs_restore: usize,
    /// Variable-length lookbehinds in UTF mode (VS-vlb-u): bodies entered,
    /// ends where the body ended elsewhere (backtracking), ends that
    /// closed the lookbehind, and retries taken.
    vlb_open: usize,
    vlb_else: usize,
    vlb_end: usize,
    vlb_retry: usize,
}

/// What a choice point of the transcription's stack is (`spec::ChoiceC`):
/// a place to go on from, a recursion's mark, an unnamed verb's, an
/// assertion condition's mark (VS-look-cond), or a lookaround's mark
/// (`spec::look_g_at`'s, VS-group; VS-accept), or an atomic group's mark
/// (`spec::MarkKind::Atomic`, VS-group; VS-sr's `(*asr:` form).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum Entry {
    At,
    Rec,
    Verb,
    Cond,
    Look,
    Atomic,
    /// A non-atomic lookaround's mark (VS-napl, `spec_napl::look_n_at`),
    /// and a closed marker (`spec_napl::closed_mark`) with the index of
    /// the mark of the lookaround it closed.
    Napl,
    Closed(usize),
    /// A scan_substring's mark (VS-scs, `spec_scs::scs_at`), and a restore
    /// marker (`spec_scs::restore_mark`) with the subject length it puts
    /// back (the transcription reads no `NOTEOL` and no true end: it
    /// models no anchor).
    Scs,
    Restore(usize),
    /// A variable-length lookbehind's mark (VS-vlb, `spec_vlb::look_v_at`),
    /// and a retry choice point (`spec_vlb::retry_c`) with the lengths
    /// left, its configuration the `LookStart`'s at the try's start.
    Vlb,
    Retry(usize),
}

/// `spec_vlb::look_v_at`: the `LookStart` at `pc` is an atomic lookbehind
/// of `min..=max` characters, `min < max`, not a condition's, outside UTF
/// mode or (VS-vlb-u, `spec_vlbu::vlbu_max`) within `LOOKN_MAX` in it,
/// with its lengths, sign and `LookEnd`.
fn look_v(prog: &Program<u8>, pc: usize) -> Option<(usize, usize, bool, usize)> {
    match *prog.insts.get(pc)? {
        Inst::LookStart {
            look,
            end,
            cond_no: None,
        } => {
            let end = end as usize;
            match look.kind {
                LookKind::Behind { min, max }
                    if look.atomic
                        && min < max
                        && pc < end
                        && matches!(prog.insts.get(end), Some(Inst::LookEnd))
                        && (!prog.utf || max <= crate::linear::native::btlookn::LOOKN_MAX) =>
                {
                    Some((min as usize, max as usize, look.negated, end))
                }
                _ => None,
            }
        }
        _ => None,
    }
}

/// `spec_vlbu::vlb_walk` from the subject's start: where the walk back of
/// up to `max` characters from `pos` ends, and how many it took (a unit
/// a character outside UTF mode).
fn vlb_walk(prog: &Program<u8>, s: &[u8], pos: usize, max: usize) -> (usize, usize) {
    let mut p = pos;
    let mut n = 0;
    while n < max && p > 0 {
        p -= 1;
        while prog.utf && p > 0 && s[p] & 0xc0 == 0x80 {
            p -= 1;
        }
        n += 1;
    }
    (p, n)
}

/// `spec_vlbu::vlb_next`: where the try after one at `pos` (below the end)
/// starts, a character on.
fn vlb_next(prog: &Program<u8>, s: &[u8], pos: usize) -> usize {
    let mut p = pos + 1;
    while prog.utf && p < s.len() && s[p] & 0xc0 == 0x80 {
        p += 1;
    }
    p
}

/// `spec_napl::look_n_at`: the `LookStart` at `pc` is a non-atomic
/// positive lookaround the state model runs (not a condition, ahead or
/// behind by one length outside UTF mode, not a one-step one), with its
/// kind and `LookEnd`. A body of one instruction is admitted behind, and
/// ahead unless it is a local item (`spec::local_item`; #1838).
fn look_n(prog: &Program<u8>, pc: usize) -> Option<(LookKind, usize)> {
    if crate::linear::native::btenc::look1_x(prog, pc) {
        return None;
    }
    match *prog.insts.get(pc)? {
        Inst::LookStart {
            look,
            end,
            cond_no: None,
        } => {
            let end = end as usize;
            let ok = !look.atomic
                && !look.negated
                && pc < end
                && matches!(prog.insts.get(end), Some(Inst::LookEnd))
                && match look.kind {
                    LookKind::Ahead => !(end == pc + 2 && local_item(&prog.insts[pc + 1])),
                    LookKind::Behind { min, max } => min == max && !prog.utf,
                    _ => false,
                };
            ok.then_some((look.kind, end))
        }
        _ => None,
    }
}

/// `spec_scs::scs_at`: the `LookStart` at `pc` is a scan_substring (not a
/// condition's, neither atomic nor negative, its `LookEnd` past it), with
/// its list and `LookEnd`.
fn scs_ref(prog: &Program<u8>, pc: usize) -> Option<(usize, usize)> {
    match *prog.insts.get(pc)? {
        Inst::LookStart {
            look,
            end,
            cond_no: None,
        } => {
            let end = end as usize;
            match look.kind {
                LookKind::ScanSubstring { list }
                    if !look.atomic
                        && !look.negated
                        && pc < end
                        && matches!(prog.insts.get(end), Some(Inst::LookEnd)) =>
                {
                    Some((list as usize, end))
                }
                _ => None,
            }
        }
        _ => None,
    }
}

/// `spec_scs::scs_span`: the span of the first group of `groups` whose
/// slots are both set, `Some(None)` if none is, and `None` where a group
/// before it has no slots.
fn scs_span(slots: &[Option<usize>], groups: &[u32]) -> Option<Option<(usize, usize)>> {
    for &g in groups {
        let g = g as usize;
        if !ref_in(slots, g) {
            return None;
        }
        if let Some(span) = ref_span(slots, g) {
            return Some(Some(span));
        }
    }
    Some(None)
}

/// `spec::local_item`: a unit item ([`unit_item`]) or a literal.
fn local_item(inst: &Inst) -> bool {
    unit_item(inst) || matches!(inst, Inst::Literal(_))
}

/// The local items that read one character: a property only if it
/// converts (`spec_prop::prop_local`), and (VS-cset) a caseless set.
fn unit_item(inst: &Inst) -> bool {
    matches!(
        inst,
        Inst::Char(_)
            | Inst::CharCaseless(..)
            | Inst::NotChar(_)
            | Inst::NotCharCaseless(..)
            | Inst::Any
            | Inst::AnyUnit
            | Inst::Class(_)
            | Inst::AnyNotNewline
            | Inst::CaselessSet(_)
    ) || matches!(inst, Inst::Prop { prop, .. } if super::unicode::operand_known(*prop))
}

/// `spec_napl::top_open`: the index of the topmost mark a group's end
/// finds (`look` for a `LookEnd`, which passes over an atomic group's), a
/// closed marker skipping its lookaround's mark and everything above it.
fn top_open(stack: &[(Config, Entry)], look: bool) -> Option<usize> {
    let mut n = stack.len();
    while n > 0 {
        match stack[n - 1].1 {
            Entry::Closed(i) if i < n - 1 => n = i,
            Entry::Closed(_) | Entry::At | Entry::Rec | Entry::Verb | Entry::Retry(_) => n -= 1,
            Entry::Atomic if look => n -= 1,
            _ => return Some(n - 1),
        }
    }
    None
}

/// `spec::back_from` over a valid UTF-8 window from the subject's start:
/// where the walk back of `n` characters from `pos` ends, `None` when
/// fewer than `n` characters precede it.
fn back_chars(s: &[u8], pos: usize, n: usize) -> Option<usize> {
    let mut p = pos;
    for _ in 0..n {
        p = p.checked_sub(1)?;
        while p > 0 && s[p] & 0xc0 == 0x80 {
            p -= 1;
        }
    }
    Some(p)
}

/// `spec::look_g_at`: the `LookStart` at `pc` is a lookaround the state
/// model runs as a group (not a condition, atomic or negative, ahead or
/// behind by one length outside UTF mode and in it within `LOOKN_MAX`,
/// `spec_lbu::behind_ok`; not a one-step one), with its kind, sign and
/// `LookEnd`.
fn look_g(prog: &Program<u8>, pc: usize) -> Option<(LookKind, bool, usize)> {
    if crate::linear::native::btenc::look1_x(prog, pc) {
        return None;
    }
    match *prog.insts.get(pc)? {
        Inst::LookStart {
            look,
            end,
            cond_no: None,
        } => {
            let end = end as usize;
            let ok = (look.atomic || look.negated)
                && pc < end
                && matches!(prog.insts.get(end), Some(Inst::LookEnd))
                && match look.kind {
                    LookKind::Ahead => true,
                    LookKind::Behind { min, max } => {
                        min == max
                            && (!prog.utf || max <= crate::linear::native::btlookn::LOOKN_MAX)
                    }
                    _ => false,
                };
            ok.then_some((look.kind, look.negated, end))
        }
        _ => None,
    }
}

/// `spec::accept_to`: where `(*ACCEPT)` at `pc` ends, scanning the stack
/// from the top down: the topmost lookaround's or condition's mark that
/// encloses `pc` outside every returned recursion, or the open call's
/// mark, whichever is nearer; `None` for the end of the match.
fn accept_to(prog: &Program<u8>, stack: &[(Config, Entry)], pc: usize) -> Option<usize> {
    let mut rets = 0usize;
    for (i, (x, e)) in stack.iter().enumerate().rev() {
        match e {
            Entry::Cond | Entry::Look => {
                let end = match prog.insts.get(x.pc) {
                    Some(&Inst::LookStart { end, .. }) => end as usize,
                    _ => continue,
                };
                if rets == 0 && x.pc < pc && pc < end {
                    return Some(i);
                }
            }
            Entry::Rec => {
                if matches!(prog.insts.get(x.pc), Some(Inst::Recurse { .. })) {
                    if rets == 0 {
                        return Some(i);
                    }
                    rets -= 1;
                } else {
                    rets += 1;
                }
            }
            _ => {}
        }
    }
    None
}

/// `spec::accept_ret`: the `GroupEnd` of the group the call at `pc`
/// calls, the first one at or after the group's start, else the first
/// one anywhere.
fn accept_ret(prog: &Program<u8>, pc: usize) -> Option<usize> {
    let Some(&Inst::Recurse { group, target, .. }) = prog.insts.get(pc) else {
        return None;
    };
    let at =
        |from: usize| (from..prog.insts.len()).find(|&k| prog.insts[k] == Inst::GroupEnd { group });
    at(target as usize).or_else(|| at(0))
}

/// `spec::empty_barred`: an empty match `NOTEMPTY` or `NOTEMPTY_ATSTART`
/// forbids (the start offset is 0 here).
fn empty_barred(c: &Config, flags: &ExecFlags) -> bool {
    c.start == c.pos && (flags.notempty || (flags.notempty_atstart && c.start == 0))
}

/// `spec::look_c_at`: the `LookStart` at `pc` is an assertion condition
/// the state model runs, with its kind, sign, `LookEnd` and "no" branch.
fn look_c(prog: &Program<u8>, pc: usize) -> Option<(LookKind, bool, usize, usize)> {
    match *prog.insts.get(pc)? {
        Inst::LookStart {
            look,
            end,
            cond_no: Some(no),
        } => {
            let end = end as usize;
            let ok = pc < end
                && matches!(prog.insts.get(end), Some(Inst::LookEnd))
                && match look.kind {
                    LookKind::Ahead => true,
                    LookKind::Behind { min, max } => min == max && !prog.utf,
                    _ => false,
                };
            ok.then_some((look.kind, look.negated, end, no as usize))
        }
        _ => None,
    }
}

/// How an attempt of the transcription ends (`spec::Ended`).
#[derive(Debug)]
enum Ended {
    Match(Found),
    NoMatch,
    Commit,
    Prune,
    Skip(usize),
}

/// `spec::count_next_c`: where a counted group's test or an
/// empty-iteration check goes on, with the choice point it pushes, or
/// `None` where it is refused.
fn count_next(c: &Config, inst: Inst, seen: &mut Seen) -> Option<(usize, Option<usize>)> {
    match inst {
        Inst::Repeat {
            reg,
            min,
            max,
            greedy,
            exit,
        } => {
            let n = *c.regs.get(reg as usize)?;
            if n < min as usize {
                seen.count_low += 1;
                Some((c.pc + 1, None))
            } else if max != u32::MAX && n >= max as usize {
                seen.count_max += 1;
                Some((exit as usize, None))
            } else if greedy {
                seen.count_greedy += 1;
                Some((c.pc + 1, Some(exit as usize)))
            } else {
                seen.count_lazy += 1;
                Some((exit as usize, Some(c.pc + 1)))
            }
        }
        Inst::NullCheck { reg, exit } => {
            if *c.regs.get(reg as usize)? == c.pos {
                seen.null_exit += 1;
                Some((exit as usize, None))
            } else {
                seen.null_on += 1;
                Some((c.pc + 1, None))
            }
        }
        _ => None,
    }
}

/// `spec::group_set_c`: `None` where the VM refuses.
fn group_set(slots: &[Option<usize>], g: usize) -> Option<bool> {
    let s = 2 * g;
    if s >= slots.len() {
        return None;
    }
    if slots[s].is_none() {
        return Some(false);
    }
    slots.get(s + 1).map(Option::is_some)
}

/// `spec::rec_group_c`: the group of the innermost open call's `Recurse`.
fn rec_group(prog: &Program<u8>, stack: &[(Config, Entry)]) -> Option<u32> {
    match prog.insts.get(stack[rec_open(prog, stack)?].0.pc) {
        Some(&Inst::Recurse { group, .. }) => Some(group),
        _ => None,
    }
}

/// `spec::cond_next_r`: where a condition on the capture state or a
/// recursion condition goes on, or `None` where it is refused.
fn cond_next(
    prog: &Program<u8>,
    c: &Config,
    stack: &[(Config, Entry)],
    inst: Inst,
    seen: &mut Seen,
) -> Option<usize> {
    let Inst::Cond { cond, no } = inst else {
        return None;
    };
    if matches!(
        cond,
        Condition::Recursion | Condition::RecursionGroup(_) | Condition::RecursionList(_)
    ) {
        // `spec::cond_r_holds`, left out with no recursion's instruction
        // (`spec::no_recurse`).
        if !prog
            .insts
            .iter()
            .any(|i| matches!(i, Inst::Recurse { .. } | Inst::GroupEnd { .. }))
        {
            return None;
        }
        let holds = match cond {
            Condition::Recursion => rec_open(prog, stack).is_some(),
            Condition::RecursionGroup(g) => rec_group(prog, stack) == Some(g),
            Condition::RecursionList(l) => match rec_group(prog, stack) {
                None => false,
                Some(r) => prog.lists.get(l as usize)?.contains(&r),
            },
            _ => return None,
        };
        if holds {
            seen.cond_r_yes += 1;
            return Some(c.pc + 1);
        }
        seen.cond_r_no += 1;
        return Some(no as usize);
    }
    let holds = match cond {
        Condition::Group(g) => group_set(&c.slots, g as usize)?,
        Condition::GroupList(l) => {
            seen.cond_list += 1;
            // `spec::group_any_c` from 0.
            let mut any = false;
            for &g in prog.lists.get(l as usize)? {
                if group_set(&c.slots, g as usize)? {
                    any = true;
                    break;
                }
            }
            any
        }
        _ => return None,
    };
    if holds {
        seen.cond_yes += 1;
        Some(c.pc + 1)
    } else {
        seen.cond_no += 1;
        Some(no as usize)
    }
}

/// `spec::ref_in`.
fn ref_in(slots: &[Option<usize>], g: usize) -> bool {
    2 * g + 1 < slots.len()
}

/// `spec::ref_span_c`.
fn ref_span(slots: &[Option<usize>], g: usize) -> Option<(usize, usize)> {
    if !ref_in(slots, g) {
        return None;
    }
    match (slots[2 * g], slots[2 * g + 1]) {
        (Some(b), Some(e)) => Some((b, e)),
        _ => None,
    }
}

/// `spec::ref_first_c` from 0.
fn ref_first(slots: &[Option<usize>], groups: &[u32]) -> Option<usize> {
    for &g in groups {
        let g = g as usize;
        if !ref_in(slots, g) {
            return None;
        }
        if ref_span(slots, g).is_some() {
            return Some(g);
        }
    }
    groups.last().map(|&g| g as usize)
}

/// `spec::lower_unit_spec`: a unit through the tables' lower-case map.
fn lower(prog: &Program<u8>, u: u8) -> u8 {
    prog.tables.lower(u)
}

/// `spec::char_at_spec` over a subject of valid UTF-8 (the subjects these
/// tests make): the unit outside UTF mode or below 0x80, else the
/// character that starts at `pos`.
fn char_at(prog: &Program<u8>, s: &[u8], pos: usize) -> Option<(u32, usize)> {
    let &u = s.get(pos)?;
    if !prog.utf || u < 0x80 {
        return Some((u32::from(u), 1));
    }
    let n = match u {
        0xc0..=0xdf => 2,
        0xe0..=0xef => 3,
        _ => 4,
    };
    let ch = std::str::from_utf8(s.get(pos..pos + n)?)
        .ok()?
        .chars()
        .next()?;
    Some((u32::from(ch), n))
}

/// `script_run::sr_pass` (SC1, VS-sr): the fold over the characters the
/// check reads from `start` in `s` cut at `end` (a character the cut
/// leaves undecodable is one unit above U+10FFFF, `script_run::sr_read`),
/// through `script_run::run_passes`.
fn sr_pass(prog: &Program<u8>, s: &[u8], start: usize, end: usize) -> bool {
    let w = &s[..end];
    let mut chars = Vec::new();
    let mut p = start;
    while p < end {
        let (c, n) = char_at(prog, w, p).unwrap_or((u32::MAX, 1));
        chars.push(c);
        p += n;
    }
    super::script_run::run_passes(&chars)
}

/// `spec::char_before_spec` over a subject of valid UTF-8 from the floor
/// 0 (the subjects these tests make): the unit before `p` outside UTF
/// mode, else the character that ends at `p`.
fn char_before(prog: &Program<u8>, s: &[u8], p: usize) -> Option<(u32, usize)> {
    if p == 0 || p > s.len() {
        return None;
    }
    if !prog.utf {
        return Some((u32::from(s[p - 1]), 1));
    }
    let mut q = p - 1;
    while q > 0 && (s[q] & 0xc0) == 0x80 {
        q -= 1;
    }
    let (c, n) = char_at(prog, s, q)?;
    (q + n == p).then_some((c, n))
}

/// `cluster::ri_before`: the Regional_Indicators that end at `p`, read
/// back to the floor 0.
fn ri_before(prog: &Program<u8>, s: &[u8], mut p: usize) -> usize {
    use cg_pcre2_unicode::props::GraphemeBreak;
    let mut count = 0;
    while let Some((c, n)) = char_before(prog, s, p) {
        if super::unicode::grapheme_break(c) != GraphemeBreak::RegionalIndicator {
            break;
        }
        count += 1;
        p -= n;
    }
    count
}

/// `spec::xg_next` (VS-X): `cluster::cluster_end`, the walk from
/// `cluster::walk_start` by `cluster::walk_next` (`cluster::breaks`,
/// `cluster::carry`) to where it stops, over `s` from the floor 0, with
/// `unicode::grapheme_break` and `unicode::joins` (GB1 proves them
/// `gb_of` and `joins_spec`).
fn cluster_end(prog: &Program<u8>, s: &[u8], x: usize, seen: &mut Seen) -> Option<usize> {
    use super::unicode::{grapheme_break, joins};
    use cg_pcre2_unicode::props::GraphemeBreak as G;
    let (c, n) = char_at(prog, s, x)?;
    let (mut left, mut end, mut lgb, mut wez) = (x, x + n, grapheme_break(c), false);
    while let Some((c, n)) = char_at(prog, s, end) {
        let rgb = grapheme_break(c);
        let ri_odd = lgb == G::RegionalIndicator
            && rgb == G::RegionalIndicator
            && !ri_before(prog, s, left).is_multiple_of(2);
        if ri_odd {
            seen.xg_ri_odd += 1;
        }
        if !joins(lgb, rgb) || (lgb == G::Zwj && rgb == G::ExtendedPictographic && !wez) || ri_odd {
            break;
        }
        wez = lgb == G::ExtendedPictographic && rgb == G::Zwj;
        if rgb != G::Extend || lgb != G::ExtendedPictographic {
            lgb = rgb;
        }
        left = end;
        end += n;
    }
    if end > x + n {
        seen.xg_long += 1;
    }
    Some(end)
}

/// `spec::nl_end` (VS-R): a CR with an LF after it as one, else a CR or
/// an LF, and under `PCRE2_BSR_UNICODE` VT, FF, NEL, LS and PS too.
fn nl_end(prog: &Program<u8>, s: &[u8], x: usize, seen: &mut Seen) -> Option<usize> {
    let (c, n) = char_at(prog, s, x)?;
    let unicode = prog.bsr == super::prog::Bsr::Unicode;
    match c {
        0x0d if s.get(x + n) == Some(&0x0a) => {
            seen.nl_crlf += 1;
            Some(x + n + 1)
        }
        0x0a | 0x0d => Some(x + n),
        0x0b | 0x0c | 0x85 | 0x2028 | 0x2029 if unicode => Some(x + n),
        _ => None,
    }
}

/// `spec::fold_turkish_i_spec`.
fn fold_turkish_i(c: u32) -> u32 {
    match c {
        0x0130 => 0x69,
        0x49 => 0x0131,
        _ => c,
    }
}

/// `spec::caseless_eq_spec` under the case options of the extra bits
/// `extra` (`unicode::CaseOpts::spec_from_extra`): the subject's `c`
/// against the reference's `d`.
fn caseless_eq(extra: u32, c: u32, d: u32) -> bool {
    let restrict = extra & EXTRA_CASELESS_RESTRICT != 0;
    let turkish = extra & EXTRA_TURKISH_CASING != 0 && !restrict;
    if turkish && matches!(d, 0x69 | 0x49 | 0x0130 | 0x0131) {
        return fold_turkish_i(c) == fold_turkish_i(d);
    }
    c == d
        || case::other_case(d) == Some(c)
        || case::caseless_set(d)
            .is_some_and(|set| !(restrict && !set.is_empty() && set[0] < 128) && set.contains(&c))
}

/// `spec::refu_walk`: the reference's text `whole[b..e]` against the view
/// `s` from `pos`, character by character; where the view's text ends.
fn refu_walk(
    prog: &Program<u8>,
    whole: &[u8],
    s: &[u8],
    b: usize,
    e: usize,
    pos: usize,
    extra: u32,
) -> Option<usize> {
    let (mut p, mut q) = (b, pos);
    while p < e {
        let (d, dl) = char_at(prog, whole, p)?;
        if p + dl > e {
            return None;
        }
        let (c, cl) = char_at(prog, s, q)?;
        if !caseless_eq(extra, c, d) {
            return None;
        }
        p += dl;
        q += cl;
    }
    Some(q)
}

/// `spec::ref_end_k`: the end of a reference to `g`, case-sensitive
/// (`spec::ref_end_c`) or caseless (`spec::refi_end_c` outside UTF and
/// UCP mode, `spec::refu_end_c` in them), or `None` when it fails; as
/// `spec_refc::ref_end_o`, the caseless one under the case options of the
/// extra bits `case` carries. The
/// captured text is read from the whole subject `whole` and compared
/// against the view `s` (a scan_substring's cut, or `whole` itself).
fn ref_end(
    prog: &Program<u8>,
    whole: &[u8],
    s: &[u8],
    c: &Config,
    g: usize,
    case: Option<u32>,
    seen: &mut Seen,
) -> Option<usize> {
    let caseless = case.is_some();
    match ref_span(&c.slots, g) {
        None => {
            if prog.compile_options & MATCH_UNSET_BACKREF != 0 {
                seen.unset_go += 1;
                Some(c.pos)
            } else {
                seen.unset_fail += 1;
                None
            }
        }
        Some((b, e)) if caseless && (prog.utf || prog.ucp) => {
            let end = if b <= e && e <= whole.len() {
                refu_walk(prog, whole, s, b, e, c.pos, case.unwrap_or(0))
            } else {
                None
            };
            if let Some(x) = end {
                seen.set_go += 1;
                seen.unicode_go += 1;
                seen.unicode_len += usize::from(x - c.pos != e - b);
            } else {
                seen.set_fail += 1;
            }
            end
        }
        Some((b, e)) => {
            let n = e.wrapping_sub(b);
            let ok = b <= e
                && e <= whole.len()
                && c.pos.checked_add(n).is_some_and(|end| end <= s.len())
                && if caseless {
                    (0..n).all(|j| lower(prog, whole[b + j]) == lower(prog, s[c.pos + j]))
                } else {
                    s[c.pos..c.pos + n] == whole[b..e]
                };
            if ok {
                seen.set_go += 1;
                Some(c.pos + n)
            } else {
                seen.set_fail += 1;
                None
            }
        }
    }
}

/// `spec::ref_next_c`: `Some(Some(e))` goes on at `e`, `Some(None)`
/// backtracks, `None` is refused.
fn ref_next(
    prog: &Program<u8>,
    whole: &[u8],
    s: &[u8],
    c: &Config,
    inst: Inst,
    seen: &mut Seen,
) -> Option<Option<usize>> {
    // `spec::ref_case_ok` holds of every program: a caseless reference is
    // specified outside UTF and UCP mode, and in them under any case
    // options, `CASELESS_RESTRICT` included (#1436).
    match inst {
        Inst::Backref { group, caseless } => {
            seen.caseless += usize::from(caseless);
            let g = group as usize;
            let case = caseless.then_some(prog.extra_options);
            ref_in(&c.slots, g).then(|| ref_end(prog, whole, s, c, g, case, seen))
        }
        Inst::BackrefList { list, caseless } => {
            seen.list += 1;
            seen.caseless += usize::from(caseless);
            let groups = prog.lists.get(list as usize)?;
            let g = ref_first(&c.slots, groups)?;
            let case = caseless.then_some(prog.extra_options);
            ref_in(&c.slots, g).then(|| ref_end(prog, whole, s, c, g, case, seen))
        }
        // VS-refc: under its own case options (`spec_refc::refc_end_c`).
        Inst::BackrefCaseless { group, extra } => {
            seen.caseless += 1;
            seen.own += 1;
            let g = group as usize;
            ref_in(&c.slots, g).then(|| ref_end(prog, whole, s, c, g, Some(extra), seen))
        }
        _ => None,
    }
}

/// Whether the single-character item `inst` takes the character `v`
/// (`spec::char_ok`).
fn char_ok(prog: &Program<u8>, inst: Inst, v: u32) -> bool {
    match inst {
        Inst::Char(c) => v == c,
        Inst::CharCaseless(a, b) => v == a || v == b,
        Inst::Class(i) => {
            let class = &prog.classes[i as usize];
            assert!(class.props.is_empty(), "class properties are not modelled");
            let bit = v < 256 && class.bits[(v >> 3) as usize] & (1 << (v & 7)) != 0;
            let range = class.ranges.iter().any(|&(lo, hi)| lo <= v && v <= hi);
            (bit || range) != class.negated
        }
        // VS-prop: `verify::prop_spec`, the property's `has_property`,
        // inverted when negated (a property that does not convert is no
        // local item).
        Inst::Prop { prop, negated } => {
            super::unicode::prop_holds(&super::prog::ClassProp { prop, negated }, v)
                .expect("a property that converts")
        }
        // VS-cset: a member of the set (`spec_cset::cset_char`).
        Inst::CaselessSet(i) => prog.sets[i as usize].contains(&v),
        _ => panic!("item not modelled: {inst:?}"),
    }
}

/// `spec::boundary_spec` outside UTF mode, from the subject's start.
fn boundary(prog: &Program<u8>, s: &[u8], pos: usize, negated: bool) -> bool {
    let before = pos > 0 && prog.tables.is_word(s[pos - 1]);
    let after = pos < s.len() && prog.tables.is_word(s[pos]);
    (before != after) != negated
}

/// `spec::rec_open`: the index of the innermost call whose recursion is
/// active, matching each return's mark with the nearest call's below it.
fn rec_open(prog: &Program<u8>, stack: &[(Config, Entry)]) -> Option<usize> {
    let mut d = 0usize;
    for (i, (x, e)) in stack.iter().enumerate().rev() {
        if *e != Entry::Rec {
            continue;
        }
        if matches!(prog.insts.get(x.pc), Some(Inst::Recurse { .. })) {
            if d == 0 {
                return Some(i);
            }
            d -= 1;
        } else {
            d += 1;
        }
    }
    None
}

/// The unnamed verb at `pc` (`spec::verb_kind`), if it is one.
fn verb_at(prog: &Program<u8>, pc: usize) -> Option<Verb> {
    match prog.insts.get(pc) {
        Some(&Inst::Verb { verb, name: None }) => match verb {
            Verb::Commit
            | Verb::Prune
            | Verb::Skip
            | Verb::Then
            | Verb::ThenBranch
            | Verb::ThenGroupEnd => Some(verb),
            _ => None,
        },
        _ => None,
    }
}

/// `spec::verb_boundary` (and `spec::verb_boundary_in`) of a verb
/// backtracked onto at `pc`, over the stack below it: the topmost open
/// call's mark, the call of a return's mark above it being passed with
/// the recursion it closed (VS-recurse-b), the topmost assertion
/// condition's mark (VS-look-cond; the only lookaround's mark the
/// transcription has) that encloses `pc` outside a returned recursion,
/// for every verb as `verbs::look_stops` stops at a condition's frame,
/// and for `(*THEN)` the topmost `ThenBranch` choice point no
/// `ThenGroupEnd` above it closes.
fn verb_boundary(
    prog: &Program<u8>,
    stack: &[(Config, Entry)],
    then: bool,
    pc: usize,
) -> Option<usize> {
    let (mut ends, mut rets) = (0usize, 0usize);
    for (i, (x, e)) in stack.iter().enumerate().rev() {
        match e {
            Entry::Cond => {
                if rets == 0
                    && look_c(prog, x.pc).is_some_and(|(_, _, end, _)| x.pc < pc && pc < end)
                {
                    return Some(i);
                }
            }
            // A negative lookaround's mark (VS-group), or of either sign
            // for `(*THEN)`.
            Entry::Look => {
                if rets == 0
                    && look_g(prog, x.pc)
                        .is_some_and(|(_, neg, end)| (then || neg) && x.pc < pc && pc < end)
                {
                    return Some(i);
                }
            }
            Entry::Rec => {
                if matches!(prog.insts.get(x.pc), Some(Inst::Recurse { .. })) {
                    if rets == 0 {
                        return Some(i);
                    }
                    rets -= 1;
                } else {
                    rets += 1;
                }
            }
            Entry::Verb if then => match verb_at(prog, x.pc) {
                Some(Verb::ThenGroupEnd) => ends += 1,
                Some(Verb::ThenBranch) => {
                    if ends == 0 {
                        return Some(i);
                    }
                    ends -= 1;
                }
                _ => {}
            },
            _ => {}
        }
    }
    None
}

/// `spec::ret_step` and `spec::ret_config`: where the `GroupEnd` of
/// `group` goes on from `c` when it returns, `Some(None)` when it goes on
/// past (the innermost recursion is into another group, or there is
/// none), `None` where it is refused (a return list past the program's).
fn ret_next(
    prog: &Program<u8>,
    stack: &[(Config, Entry)],
    c: &Config,
    group: u32,
    seen: &mut Seen,
) -> Option<Option<Config>> {
    let Some(i) = rec_open(prog, stack) else {
        seen.rec_pass += 1;
        return Some(None);
    };
    let x = &stack[i].0;
    let Some(&Inst::Recurse {
        group: g, returns, ..
    }) = prog.insts.get(x.pc)
    else {
        return None;
    };
    if g != group {
        seen.rec_pass += 1;
        return Some(None);
    }
    let list: Vec<u32> = match returns {
        None => Vec::new(),
        Some(l) => prog.lists.get(l as usize)?.clone(),
    };
    seen.rec_ret += 1;
    if !list.is_empty() {
        seen.rec_kept += 1;
    }
    if x.regs != c.regs {
        seen.rec_regs += 1;
    }
    let slots = (0..c.slots.len())
        .map(|k| {
            if list.iter().any(|&g| g as usize == k / 2) {
                c.slots[k]
            } else {
                x.slots[k]
            }
        })
        .collect();
    Some(Some(Config {
        pc: x.pc + 1,
        pos: c.pos,
        regs: x.regs.clone(),
        slots,
        start: c.start,
    }))
}

/// `spec::vm_run_c` from `spec::start_config` at `at` with no choice point,
/// for at most `fuel` steps; `None` when the fuel runs out or the step is
/// one the state model refuses. With `spec::vm_run_cv`'s arms for the
/// instructions it takes beyond `vm_run_c`'s (VS-cond, VS-count,
/// VS-recurse, VS-look-cond, VS-accept), and `look_g_at`'s lookarounds
/// (VS-group); a step here is not a unit of the spec's fuel. `flags` are
/// the match's (`spec::match_ok`, `spec::accept_end`), with the start
/// offset 0.
fn run_c(
    prog: &Program<u8>,
    s: &[u8],
    at: usize,
    fuel: usize,
    seen: &mut Seen,
    flags: &ExecFlags,
) -> Option<Ended> {
    let mut c = Config {
        pc: 0,
        pos: at,
        regs: vec![0; prog.regs as usize],
        slots: vec![None; 2 * (prog.captures as usize + 1)],
        start: at,
    };
    // The choice points, each with what it is: a place, a recursion's
    // mark (`spec::ChoiceC::Rec`) or a verb's (`spec::ChoiceC::Verb`).
    let mut stack: Vec<(Config, Entry)> = Vec::new();
    // The view in force (VS-scs): the subject cut where a scan_substring
    // scans, `s` itself outside one.
    let whole = s;
    let mut s: &[u8] = s;
    for _ in 0..fuel {
        let inst = *prog.insts.get(c.pc)?;
        let go = match inst {
            Inst::Jump(t) => {
                c.pc = t as usize;
                true
            }
            Inst::Cond { .. } => {
                c.pc = cond_next(prog, &c, &stack, inst, seen)?;
                true
            }
            Inst::Repeat { .. } | Inst::NullCheck { .. } => {
                let (t, choice) = count_next(&c, inst, seen)?;
                if let Some(pc) = choice {
                    stack.push((Config { pc, ..c.clone() }, Entry::At));
                }
                c.pc = t;
                true
            }
            Inst::RegSet { reg, value } => {
                *c.regs.get_mut(reg as usize)? = value as usize;
                c.pc += 1;
                true
            }
            Inst::RegIncr { reg } => {
                *c.regs.get_mut(reg as usize)? += 1;
                c.pc += 1;
                true
            }
            Inst::Split { first, second } => {
                stack.push((
                    Config {
                        pc: second as usize,
                        ..c.clone()
                    },
                    Entry::At,
                ));
                c.pc = first as usize;
                true
            }
            // A call (VS-recurse): its mark pushed, on into the group.
            Inst::Recurse { target, .. } => {
                seen.rec_call += 1;
                stack.push((c.clone(), Entry::Rec));
                c.pc = target as usize;
                true
            }
            // A called group's end: a return from the innermost recursion
            // if it is into the group, its mark pushed; else on past it.
            Inst::GroupEnd { group } => {
                match ret_next(prog, &stack, &c, group, seen)? {
                    Some(n) => {
                        stack.push((c.clone(), Entry::Rec));
                        c = n;
                    }
                    None => c.pc += 1,
                }
                true
            }
            Inst::Fail => false,
            // `spec::match_ok`.
            Inst::Match => {
                if empty_barred(&c, flags) || (flags.endanchored && c.pos != s.len()) {
                    false
                } else {
                    return Some(Ended::Match((c.start, c.pos, c.slots)));
                }
            }
            // An unnamed `(*ACCEPT)` (VS-accept, `spec::accept_step` and
            // `spec::accept_end`).
            Inst::Verb {
                verb: Verb::Accept,
                name: None,
            } => match accept_to(prog, &stack, c.pc) {
                Some(i) => {
                    let (m, e) = stack[i].clone();
                    match e {
                        // A lookaround or a condition ends, the topmost
                        // one's mark (`spec::top_mark`, VS-accept-b), the
                        // stack cut to below it, the match start put back
                        // (`spec::accept_look`).
                        Entry::Look | Entry::Cond => {
                            let t = stack
                                .iter()
                                .rposition(|(_, e)| matches!(e, Entry::Look | Entry::Cond))?;
                            let (m, e) = stack[t].clone();
                            if c.start != m.start {
                                seen.acc_start += 1;
                            }
                            stack.truncate(t);
                            let target = if e == Entry::Cond {
                                seen.acc_cond += 1;
                                let (_, negated, end, no) = look_c(prog, m.pc)?;
                                Some(if negated { no } else { end + 1 })
                            } else {
                                let (_, negated, end) = look_g(prog, m.pc)?;
                                if negated {
                                    seen.acc_look_neg += 1;
                                    None
                                } else {
                                    seen.acc_look += 1;
                                    Some(end + 1)
                                }
                            };
                            match target {
                                Some(t) => {
                                    c.pc = t;
                                    c.pos = m.pos;
                                    c.start = m.start;
                                    true
                                }
                                None => false,
                            }
                        }
                        // A recursion returns through its group's end, the
                        // stack cut to just above the call's mark.
                        _ => {
                            seen.acc_ret += 1;
                            stack.truncate(i + 1);
                            c.pc = accept_ret(prog, m.pc)?;
                            true
                        }
                    }
                }
                None => {
                    if empty_barred(&c, flags) {
                        seen.acc_empty += 1;
                        false
                    } else if flags.endanchored && c.pos != s.len() {
                        seen.acc_end += 1;
                        return Some(Ended::NoMatch);
                    } else {
                        seen.acc_match += 1;
                        return Some(Ended::Match((c.start, c.pos, c.slots)));
                    }
                }
            },
            Inst::WordBoundary { negated } => {
                let b = boundary(prog, s, c.pos, negated);
                c.pc += usize::from(b);
                b
            }
            Inst::Literal(i) => {
                let lit = &prog.literals[i as usize];
                let b = s.get(c.pos..).is_some_and(|t| t.starts_with(lit));
                if b {
                    c.pos += lit.len();
                    c.pc += 1;
                }
                b
            }
            Inst::Char(_)
            | Inst::CharCaseless(..)
            | Inst::Class(_)
            | Inst::Prop { .. }
            | Inst::CaselessSet(_) => {
                let at = char_at(prog, s, c.pos);
                match at.filter(|&(v, _)| char_ok(prog, inst, v)) {
                    Some((_, n)) => {
                        seen.prop_go += usize::from(matches!(inst, Inst::Prop { .. }));
                        seen.cset_go += usize::from(matches!(inst, Inst::CaselessSet(_)));
                        c.pos += n;
                        c.pc += 1;
                        true
                    }
                    None => {
                        seen.prop_fail +=
                            usize::from(matches!(inst, Inst::Prop { .. }) && at.is_some());
                        seen.cset_fail +=
                            usize::from(matches!(inst, Inst::CaselessSet(_)) && at.is_some());
                        false
                    }
                }
            }
            Inst::RepeatOne { min, max, mode } => {
                assert_eq!(
                    mode,
                    RepeatMode::Possessive,
                    "only possessive repeats are modelled"
                );
                let item = prog.insts[c.pc + 1];
                let want = if max == u32::MAX {
                    usize::MAX
                } else {
                    max as usize
                };
                let mut n = 0usize;
                while n < want {
                    match char_at(prog, s, c.pos).filter(|&(v, _)| char_ok(prog, item, v)) {
                        Some((_, k)) => c.pos += k,
                        None => break,
                    }
                    seen.prop_rep += usize::from(matches!(item, Inst::Prop { .. }));
                    seen.cset_rep += usize::from(matches!(item, Inst::CaselessSet(_)));
                    n += 1;
                }
                let b = n >= min as usize;
                if b {
                    c.pc += 2;
                }
                b
            }
            Inst::RegSavePos { reg } => {
                *c.regs.get_mut(reg as usize)? = c.pos;
                c.pc += 1;
                true
            }
            Inst::Save(slot) => {
                *c.slots.get_mut(slot as usize)? = Some(c.pos);
                c.pc += 1;
                true
            }
            Inst::Capture { group, reg } => {
                let start = *c.regs.get(reg as usize)?;
                let g = group as usize;
                if 2 * g + 1 >= c.slots.len() {
                    return None;
                }
                c.slots[2 * g] = Some(start);
                c.slots[2 * g + 1] = Some(c.pos);
                c.pc += 1;
                true
            }
            Inst::SetStart => {
                c.start = c.pos;
                c.pc += 1;
                true
            }
            Inst::Backref { .. } | Inst::BackrefList { .. } | Inst::BackrefCaseless { .. } => {
                match ref_next(prog, whole, s, &c, inst, seen)? {
                    Some(e) => {
                        c.pos = e;
                        c.pc += 1;
                        true
                    }
                    None => false,
                }
            }
            // An unnamed verb (VS-verbs): its choice point pushed, on past
            // it.
            Inst::Verb { .. } if verb_at(prog, c.pc).is_some() => {
                stack.push((c.clone(), Entry::Verb));
                c.pc += 1;
                true
            }
            // A scan_substring (VS-scs, `spec_scs::scs_step`): with no group
            // of its list set it fails at once; else its mark and a restore
            // marker of the view pushed, into the body at the group's start
            // over the subject cut at the group's end.
            Inst::LookStart { .. } if scs_ref(prog, c.pc).is_some() => {
                let (list, _) = scs_ref(prog, c.pc)?;
                match scs_span(&c.slots, prog.lists.get(list)?)? {
                    None => {
                        seen.scs_none += 1;
                        false
                    }
                    Some((from, to)) => {
                        if from > to || to > whole.len() {
                            return None;
                        }
                        seen.scs_open += 1;
                        stack.push((c.clone(), Entry::Scs));
                        stack.push((
                            Config {
                                pos: s.len(),
                                ..c.clone()
                            },
                            Entry::Restore(s.len()),
                        ));
                        s = &whole[..to];
                        c.pc += 1;
                        c.pos = from;
                        true
                    }
                }
            }
            // Its end, where `top_open` finds the restore marker its start
            // pushed with its mark just below: the stack kept, a restore
            // marker of the scanned view and a closed marker pushed, on past
            // the `LookEnd` at the mark's position over the outer view.
            Inst::LookEnd
                if top_open(&stack, true).is_some_and(|t| {
                    t > 0
                        && matches!(stack[t].1, Entry::Restore(_))
                        && stack[t - 1].1 == Entry::Scs
                        && scs_ref(prog, stack[t - 1].0.pc).is_some_and(|(_, end)| end == c.pc)
                }) =>
            {
                let t = top_open(&stack, true)?;
                let Entry::Restore(len) = stack[t].1 else {
                    return None;
                };
                let m = stack[t - 1].0.clone();
                seen.scs_closed += 1;
                stack.push((
                    Config {
                        pos: s.len(),
                        ..c.clone()
                    },
                    Entry::Restore(s.len()),
                ));
                stack.push((c.clone(), Entry::Closed(t - 1)));
                s = &whole[..len];
                c.pc += 1;
                c.pos = m.pos;
                true
            }
            // A non-atomic lookaround (VS-napl, `spec_napl::napl_step`): its
            // mark pushed, into the body; a lookbehind too near the floor
            // (here the subject's start) backtracks.
            Inst::LookStart { .. } if look_n(prog, c.pc).is_some() => {
                let (kind, end) = look_n(prog, c.pc)?;
                let back = match kind {
                    LookKind::Behind { max, .. } => max as usize,
                    _ => 0,
                };
                if c.pos >= back {
                    seen.napl_open += 1;
                    if end == c.pc + 2 {
                        seen.napl_one += 1;
                    }
                    stack.push((c.clone(), Entry::Napl));
                    c.pos -= back;
                    c.pc += 1;
                    true
                } else {
                    seen.napl_short += 1;
                    false
                }
            }
            // Its end, where `top_open`'s mark is its own: the stack kept,
            // a closed marker pushed over it, on past the `LookEnd` at the
            // mark's position with the state kept.
            Inst::LookEnd
                if top_open(&stack, true).is_some_and(|t| {
                    stack[t].1 == Entry::Napl
                        && look_n(prog, stack[t].0.pc).is_some_and(|(_, end)| end == c.pc)
                }) =>
            {
                let t = top_open(&stack, true)?;
                let m = stack[t].0.clone();
                seen.napl_closed += 1;
                stack.push((c.clone(), Entry::Closed(t)));
                c.pc += 1;
                c.pos = m.pos;
                true
            }
            // A variable-length lookbehind (VS-vlb, VS-vlb-u,
            // `spec_vlb::vlb_step`): the walk back of up to `max`
            // characters; with fewer than `min`, a failed body's verdict;
            // else its mark, the retry while a shorter length is left, and
            // into the body at the walk's end.
            Inst::LookStart { .. } if look_v(prog, c.pc).is_some() => {
                let (min, max, negated, end) = look_v(prog, c.pc)?;
                let (start, chars) = vlb_walk(prog, s, c.pos, max);
                if chars < min {
                    if negated {
                        c.pc = end + 1;
                        true
                    } else {
                        false
                    }
                } else {
                    seen.vlb_open += usize::from(prog.utf);
                    stack.push((c.clone(), Entry::Vlb));
                    if chars > min {
                        stack.push((
                            Config {
                                pos: start,
                                ..c.clone()
                            },
                            Entry::Retry(chars - min),
                        ));
                    }
                    c.pos = start;
                    c.pc += 1;
                    true
                }
            }
            // Its end, where its mark is the topmost: a body that ended
            // elsewhere than the mark's position fails with the stack kept;
            // else the stack cut to below the mark, a positive one on past
            // the `LookEnd` at the mark's position, a negative one failing.
            Inst::LookEnd if top_open(&stack, true).is_some_and(|i| stack[i].1 == Entry::Vlb) => {
                let i = top_open(&stack, true)?;
                let m = stack[i].0.clone();
                let (_, _, negated, end) = look_v(prog, m.pc)?;
                if end != c.pc {
                    return None;
                }
                if c.pos != m.pos {
                    seen.vlb_else += usize::from(prog.utf);
                    false
                } else {
                    seen.vlb_end += usize::from(prog.utf);
                    stack.truncate(i);
                    if negated {
                        false
                    } else {
                        c.pc = end + 1;
                        c.pos = m.pos;
                        true
                    }
                }
            }
            // An assertion condition (VS-look-cond, `spec::cond_step`): its
            // mark pushed, into the body; a lookbehind too near the floor
            // (here the subject's start) goes where a failed body goes.
            Inst::LookStart { .. } if look_c(prog, c.pc).is_some() => {
                let (kind, negated, end, no) = look_c(prog, c.pc)?;
                let back = match kind {
                    LookKind::Behind { max, .. } => max as usize,
                    _ => 0,
                };
                if c.pos >= back {
                    stack.push((c.clone(), Entry::Cond));
                    c.pos -= back;
                    c.pc += 1;
                } else {
                    seen.lc_short += 1;
                    c.pc = if negated { end + 1 } else { no };
                }
                true
            }
            // A lookaround the state model runs as a group (VS-group,
            // `spec::group_step`): its mark pushed, into the body; a
            // lookbehind too near the floor cannot match.
            Inst::LookStart { .. } if look_g(prog, c.pc).is_some() => {
                let (kind, negated, end) = look_g(prog, c.pc)?;
                let back = match kind {
                    LookKind::Behind { max, .. } => max as usize,
                    _ => 0,
                };
                // VS-lbu-c: in UTF mode the walk back is of characters
                // (`spec_lbu::behind_u`).
                let to = if prog.utf {
                    back_chars(s, c.pos, back)
                } else {
                    c.pos.checked_sub(back)
                };
                if let Some(to) = to {
                    seen.lbu_open +=
                        usize::from(prog.utf && matches!(kind, LookKind::Behind { .. }));
                    stack.push((c.clone(), Entry::Look));
                    c.pos = to;
                    c.pc += 1;
                    true
                } else if negated {
                    c.pc = end + 1;
                    true
                } else {
                    false
                }
            }
            // A lookaround's end: the stack cut to below its mark; a
            // positive one goes on past the `LookEnd` at the mark's
            // position, a negative one fails.
            Inst::LookEnd
                if stack
                    .iter()
                    .rposition(|(_, e)| *e == Entry::Cond || *e == Entry::Look)
                    .is_some_and(|i| stack[i].1 == Entry::Look) =>
            {
                let i = stack.iter().rposition(|(_, e)| *e == Entry::Look)?;
                let m = stack[i].0.clone();
                let (kind, negated, end) = look_g(prog, m.pc)?;
                if end != c.pc {
                    return None;
                }
                seen.lbu_end += usize::from(prog.utf && matches!(kind, LookKind::Behind { .. }));
                stack.truncate(i);
                if negated {
                    false
                } else {
                    c.pc = end + 1;
                    c.pos = m.pos;
                    true
                }
            }
            // `\X` (VS-X, `spec::xg_next`): on past it at the end of the
            // cluster that starts at the position, backtracking where none
            // does.
            Inst::ExtGrapheme => match cluster_end(prog, s, c.pos, seen) {
                Some(e) => {
                    seen.xg_go += 1;
                    c.pos = e;
                    c.pc += 1;
                    true
                }
                None => {
                    seen.xg_fail += 1;
                    false
                }
            },
            // `\R` (VS-R, `spec::nl_next`): on past the newline that starts
            // at the position, backtracking where none does.
            Inst::AnyNewline => match nl_end(prog, s, c.pos, seen) {
                Some(e) => {
                    seen.nl_go += 1;
                    c.pos = e;
                    c.pc += 1;
                    true
                }
                None => {
                    seen.nl_fail += 1;
                    false
                }
            },
            // A callout point (VS-callout): with no callout function, on
            // at the same position.
            Inst::Callout(_) => {
                seen.co_go += 1;
                c.pc += 1;
                true
            }
            // A script run's check (VS-sr, `spec::sr_next`): on past it
            // where the run from its register to the position passes,
            // backtracking where not.
            Inst::ScriptRun { reg } => {
                let start = *c.regs.get(reg as usize)?;
                if start >= c.pos {
                    seen.sr_empty += 1;
                    c.pc += 1;
                    true
                } else {
                    if c.pos > s.len() {
                        return None;
                    }
                    let ok = sr_pass(prog, s, start, c.pos);
                    if ok {
                        seen.sr_pass += 1;
                        c.pc += 1;
                    } else {
                        seen.sr_fail += 1;
                    }
                    ok
                }
            }
            // An atomic group (VS-group, `spec::group_step`): its mark
            // pushed, and at its end the stack cut to below the topmost
            // mark, which must be its own.
            Inst::AtomicStart => {
                stack.push((c.clone(), Entry::Atomic));
                c.pc += 1;
                true
            }
            Inst::AtomicEnd => {
                // (`spec::top_mark`, or with closed markers on the stack
                // `spec_napl::top_open`, VS-napl.)
                let i = top_open(&stack, false)?;
                if stack[i].1 != Entry::Atomic {
                    return None;
                }
                seen.atomic_end += 1;
                let top = stack
                    .iter()
                    .rev()
                    .find(|(_, e)| !matches!(e, Entry::At | Entry::Rec | Entry::Verb));
                if top.is_some_and(|(_, e)| matches!(e, Entry::Closed(_))) {
                    seen.napl_atomic += 1;
                }
                stack.truncate(i);
                c.pc += 1;
                true
            }
            // Its end: the stack cut to below the topmost condition's mark,
            // on at the mark's position past the `LookEnd` (positive) or to
            // the "no" branch (negative), with the match start put back.
            Inst::LookEnd => {
                let i = stack.iter().rposition(|(_, e)| *e == Entry::Cond)?;
                let m = stack[i].0.clone();
                let (_, negated, end, no) = look_c(prog, m.pc)?;
                if end != c.pc {
                    return None;
                }
                seen.lc_matched += 1;
                if c.start != m.start {
                    seen.lc_start += 1;
                }
                stack.truncate(i);
                c.pc = if negated { no } else { end + 1 };
                c.pos = m.pos;
                c.start = m.start;
                true
            }
            _ => panic!("instruction not modelled: {inst:?}"),
        };
        if !go {
            // `vm_back_cv`: no match with no choice point left; a
            // recursion's mark is dropped (VS-recurse); a verb's choice
            // point finds its boundary below it and cuts the stack to it,
            // or ends the attempt with its outcome (VS-verbs).
            loop {
                match stack.pop() {
                    Some((x, Entry::At)) => {
                        c = x;
                        break;
                    }
                    Some((x, Entry::Rec)) => {
                        if matches!(prog.insts.get(x.pc), Some(Inst::GroupEnd { .. })) {
                            seen.rec_back += 1;
                        }
                    }
                    // An assertion condition's body failed (VS-look-cond):
                    // from the mark, past the `LookEnd` (negative) or to the
                    // "no" branch (positive).
                    Some((x, Entry::Cond)) => {
                        let (_, negated, end, no) = look_c(prog, x.pc)?;
                        seen.lc_failed += 1;
                        c = Config {
                            pc: if negated { end + 1 } else { no },
                            ..x
                        };
                        break;
                    }
                    // A lookaround's body failed (VS-group): a negative one
                    // holds, past its `LookEnd` from the mark; a positive
                    // one fails on.
                    Some((x, Entry::Look)) => {
                        let (_, negated, end) = look_g(prog, x.pc)?;
                        if negated {
                            c = Config { pc: end + 1, ..x };
                            break;
                        }
                    }
                    // An atomic group's body failed: on down the stack.
                    Some((_, Entry::Atomic)) => {}
                    // VS-napl: a non-atomic lookaround's body failed, and
                    // what follows its end failed, back into its body: on
                    // down the stack.
                    Some((_, Entry::Napl)) => {}
                    Some((_, Entry::Closed(_))) => seen.napl_back += 1,
                    // VS-scs: a scan_substring's body failed: on down the
                    // stack; a restore marker puts its view back.
                    Some((_, Entry::Scs)) => {}
                    // VS-vlb: every length of a variable-length
                    // lookbehind's body failed: a negative one holds, past
                    // its `LookEnd` from the mark; a positive one fails on.
                    Some((x, Entry::Vlb)) => {
                        let (_, _, negated, end) = look_v(prog, x.pc)?;
                        if negated {
                            c = Config { pc: end + 1, ..x };
                            break;
                        }
                    }
                    // A retry (`spec_vlb::retry_step`): the mark below gives
                    // where the assertion started; the next try a character
                    // later, while a length is left and it is not past
                    // there, with the next retry while one is left after it.
                    Some((x, Entry::Retry(left))) => {
                        let o = match stack.last() {
                            Some((o, Entry::Vlb)) => o.pos,
                            _ => return None,
                        };
                        if x.pos >= s.len() {
                            continue;
                        }
                        let next = vlb_next(prog, s, x.pos);
                        if left == 0 || next > o {
                            continue;
                        }
                        seen.vlb_retry += usize::from(prog.utf);
                        if left > 1 {
                            stack.push((
                                Config {
                                    pos: next,
                                    ..x.clone()
                                },
                                Entry::Retry(left - 1),
                            ));
                        }
                        c = Config {
                            pc: x.pc + 1,
                            pos: next,
                            ..x
                        };
                        break;
                    }
                    Some((_, Entry::Restore(len))) => {
                        seen.scs_restore += 1;
                        s = &whole[..len];
                    }
                    Some((x, Entry::Verb)) => {
                        let verb = verb_at(prog, x.pc)?;
                        if matches!(verb, Verb::ThenBranch | Verb::ThenGroupEnd) {
                            continue;
                        }
                        match verb_boundary(prog, &stack, verb == Verb::Then, x.pc) {
                            Some(b) => {
                                if stack[b].1 == Entry::Rec {
                                    seen.verb_call += 1;
                                } else if stack[b].1 == Entry::Cond {
                                    seen.lc_verb += 1;
                                } else {
                                    seen.verb_other += 1;
                                }
                                stack.truncate(b + 1);
                            }
                            None => {
                                seen.verb_none += 1;
                                return Some(match verb {
                                    Verb::Commit => Ended::Commit,
                                    Verb::Skip => Ended::Skip(x.pos),
                                    _ => Ended::Prune,
                                });
                            }
                        }
                    }
                    None => return Some(Ended::NoMatch),
                }
            }
        }
    }
    None
}

/// Every subject of up to `max` pieces from `pieces`.
fn subjects_of(pieces: &[&[u8]], max: usize) -> Vec<Vec<u8>> {
    let mut out = vec![Vec::new()];
    let mut layer = vec![Vec::new()];
    for _ in 0..max {
        let mut next = Vec::with_capacity(layer.len() * pieces.len());
        for s in &layer {
            for &u in pieces {
                let mut t: Vec<u8> = s.clone();
                t.extend_from_slice(u);
                next.push(t);
            }
        }
        out.extend(next.iter().cloned());
        layer = next;
    }
    out
}

/// Every subject of length up to `max` over `alphabet`.
fn subjects(alphabet: &[u8], max: usize) -> Vec<Vec<u8>> {
    let pieces: Vec<&[u8]> = alphabet.chunks(1).collect();
    subjects_of(&pieces, max)
}

/// Runs the model and the VM at every start of every subject, and checks
/// they agree: the same match span and capture slots past group 0, or
/// both no match.
fn agree(pattern: &[u8], options: u32, alphabet: &[u8], max: usize) -> Seen {
    agree_on(
        pattern,
        &CompileOptions::with_options(options),
        subjects(alphabet, max),
    )
}

/// [`agree`] in UTF mode (and UCP mode too when `ucp` is set), with
/// `extra` as the extra options, over subjects of up to `max` of the
/// characters `chars`, starting at each character.
fn agree_utf(pattern: &str, ucp: bool, extra: u32, chars: &[&str], max: usize) -> Seen {
    let mut co = CompileOptions::with_options(
        crate::options::UTF | if ucp { crate::options::UCP } else { 0 },
    );
    co.extra_options = extra;
    let pieces: Vec<&[u8]> = chars.iter().map(|c| c.as_bytes()).collect();
    agree_on(pattern.as_bytes(), &co, subjects_of(&pieces, max))
}

/// [`agree`] over the subjects `all`.
fn agree_on(pattern: &[u8], co: &CompileOptions, all: Vec<Vec<u8>>) -> Seen {
    agree_flags(pattern, co, all, &ExecFlags::default())
}

/// [`agree_on`] under the match flags `flags`.
fn agree_flags(pattern: &[u8], co: &CompileOptions, all: Vec<Vec<u8>>, flags: &ExecFlags) -> Seen {
    let re: Regex = match Regex::new(pattern, co) {
        Ok(re) => re,
        Err(e) => panic!("{:?}: {e:?}", String::from_utf8_lossy(pattern)),
    };
    let vp = match re.program().vm() {
        Some(vp) => vp,
        None => panic!("{:?}: no VM program", String::from_utf8_lossy(pattern)),
    };
    let prog: &Program<u8> = vp;
    assert!(
        prog.insts.iter().any(|i| matches!(
            i,
            Inst::Backref { .. }
                | Inst::BackrefList { .. }
                | Inst::BackrefCaseless { .. }
                | Inst::Cond { .. }
                | Inst::Repeat { .. }
                | Inst::NullCheck { .. }
                | Inst::Recurse { .. }
                | Inst::LookStart {
                    cond_no: Some(_),
                    ..
                }
                | Inst::Verb {
                    verb: Verb::Accept,
                    ..
                }
                | Inst::ScriptRun { .. }
                | Inst::ExtGrapheme
                | Inst::AnyNewline
                | Inst::Prop { .. }
                | Inst::LookStart {
                    look: super::prog::Look { atomic: false, .. },
                    ..
                }
                | Inst::CaselessSet(_)
                | Inst::Callout(_)
        )) || (0..prog.insts.len()).any(|k| look_v(prog, k).is_some()),
        "{:?} has no backreference, condition, counted group, empty-iteration check, call, (*ACCEPT), script run, \\X, \\R, \\p, non-atomic lookaround, caseless set or callout",
        String::from_utf8_lossy(pattern)
    );
    let mut seen = Seen::default();
    let mut state = MatchState::new();
    for s in all {
        for at in 0..=s.len() {
            if prog.utf && at < s.len() && (s[at] & 0xc0) == 0x80 {
                continue;
            }
            let model = run_c(prog, &s, at, 1 << 16, &mut seen, flags);
            let mut budget = Budget::default();
            let input = Input {
                subject: &s,
                start_offset: 0,
                at,
                flags: *flags,
            };
            let out = super::exec(vp, &input, &mut state, &mut budget, None);
            let what = || {
                format!(
                    "{:?} on {:?} at {at}",
                    String::from_utf8_lossy(pattern),
                    String::from_utf8_lossy(&s)
                )
            };
            match (model, out) {
                (
                    Some(Ended::Match((start, end, slots))),
                    Outcome::Match { start: s0, end: e0 },
                ) => {
                    assert_eq!((start, end), (s0, e0), "span: {}", what());
                    assert_eq!(&slots[2..], &state.slots()[2..], "slots: {}", what());
                }
                (Some(Ended::NoMatch), Outcome::NoMatch)
                | (Some(Ended::Commit), Outcome::Commit)
                | (Some(Ended::Prune), Outcome::Prune) => {}
                (Some(Ended::Skip(to)), Outcome::Skip { to: t0 }) => {
                    assert_eq!(to, t0, "skip: {}", what());
                }
                (m, o) => panic!("model {m:?}, VM {o:?}: {}", what()),
            }
        }
    }
    seen
}

#[test]
fn backrefs_answer_as_the_state_model() {
    // A doubled word: set groups whose text is there and is not.
    let seen = agree(b"\\b(\\w+) \\1\\b", 0, b"ab ", 8);
    assert!(seen.set_go > 0 && seen.set_fail > 0, "{seen:?}");

    // An optional group: unset where it did not match, by default failing
    // and under PCRE2_MATCH_UNSET_BACKREF matching empty.
    for (options, unset_go) in [(0, false), (MATCH_UNSET_BACKREF, true)] {
        for pattern in [&b"(a)?\\1"[..], b"(?:(a)|b)\\1"] {
            let seen = agree(pattern, options, b"ab", 6);
            assert!(seen.set_go > 0 && seen.set_fail > 0, "{seen:?}");
            if unset_go {
                assert!(seen.unset_go > 0 && seen.unset_fail == 0, "{seen:?}");
            } else {
                assert!(seen.unset_fail > 0 && seen.unset_go == 0, "{seen:?}");
            }
        }
    }

    // Duplicate names: a `BackrefList` to the first set group of the list,
    // with one of them set, both, or neither.
    for options in [0, MATCH_UNSET_BACKREF] {
        for pattern in [
            &b"(?J)(?<n>a)|(?<n>b)\\k<n>"[..],
            b"(?J)(?:(?<n>a)|(?<n>b))\\k<n>",
            b"(?J)(?<n>a)(?<n>b)\\k<n>",
            b"(?J)(?:(?<n>a)|(?<n>b))?\\k<n>",
        ] {
            let seen = agree(pattern, options, b"ab", 6);
            assert!(
                seen.list > 0 && seen.set_go > 0 && seen.set_fail > 0,
                "{seen:?}"
            );
        }
    }
    let seen = agree(b"(?J)(?:(?<n>a)|(?<n>b))?\\k<n>", 0, b"ab", 6);
    assert!(seen.unset_fail > 0, "{seen:?}");
    let seen = agree(
        b"(?J)(?:(?<n>a)|(?<n>b))?\\k<n>",
        MATCH_UNSET_BACKREF,
        b"ab",
        6,
    );
    assert!(seen.unset_go > 0, "{seen:?}");
}

#[test]
fn caseless_backrefs_answer_as_the_state_model() {
    // A caseless reference outside UTF and UCP mode (VS-ref-i): the
    // group's text matched up to the tables' lower case, unit by unit.
    for pattern in [
        &b"([ab])(?i:\\1)"[..],
        b"(?i)\\b(\\w+) \\1\\b",
        b"(?i)(a)?\\1",
        b"(?i)(?:(a)|b)\\1",
    ] {
        for options in [0, MATCH_UNSET_BACKREF] {
            let seen = agree(pattern, options, b"aAb ", 5);
            assert!(
                seen.caseless > 0 && seen.set_go > 0 && seen.set_fail > 0,
                "{:?}: {seen:?}",
                String::from_utf8_lossy(pattern)
            );
        }
    }
    // Duplicate names, compared caselessly.
    for options in [0, MATCH_UNSET_BACKREF] {
        let seen = agree(b"(?J)(?:(?<n>a)|(?<n>B))(?i:\\k<n>)", options, b"aAbB", 5);
        assert!(
            seen.list > 0 && seen.caseless > 0 && seen.set_go > 0 && seen.set_fail > 0,
            "{seen:?}"
        );
    }
}

#[test]
fn caseless_backrefs_in_utf_answer_as_the_state_model() {
    // VS-ref-iU: character by character up to Unicode case folding, so
    // the subject's text can be longer or shorter than the group's (the
    // Kelvin sign, the long s), through other cases and caseless sets.
    let cases: [(&str, &[&str]); 6] = [
        ("(k)(?i:\\1)", &["k", "K", "\u{212a}", "x"]),
        ("(k|S)(?i:\\1)", &["k", "K", "\u{212a}", "s", "\u{17f}"]),
        ("(\u{212a}k|K)(?i:\\1)", &["k", "K", "\u{212a}"]),
        (
            "(\u{e9}|\u{3c3})(?i:\\1)",
            &["\u{e9}", "\u{c9}", "e", "\u{3a3}", "\u{3c2}"],
        ),
        ("(?i)(a)?\\1", &["a", "A", "b"]),
        ("(?i)(?:(a)|b)\\1", &["a", "A", "b"]),
    ];
    for (pattern, chars) in cases {
        for ucp in [false, true] {
            let seen = agree_utf(pattern, ucp, 0, chars, 4);
            assert!(
                seen.caseless > 0 && seen.unicode_go > 0 && seen.set_fail > 0,
                "{pattern:?}: {seen:?}"
            );
        }
    }
    let seen = agree_utf("(k)(?i:\\1)", false, 0, &["k", "\u{212a}"], 3);
    assert!(seen.unicode_len > 0, "{seen:?}");
    // Turkish casing: `i` with U+0130, `I` with U+0131.
    let seen = agree_utf(
        "(i|I)(?i:\\1)",
        false,
        EXTRA_TURKISH_CASING,
        &["i", "I", "\u{130}", "\u{131}"],
        3,
    );
    assert!(seen.unicode_go > 0 && seen.set_fail > 0, "{seen:?}");
    // CASELESS_RESTRICT (#1436): a caseless set that starts with an ASCII
    // character is ignored, so `k` and the Kelvin sign, `s` and the long
    // s, no longer match each other, while the sigmas' set, which starts
    // with U+03A3, still applies. (With Turkish casing it does not
    // compile, ERROR_EXTRA_CASING_INCOMPATIBLE.)
    let restrict: [(&str, &[&str]); 5] = [
        ("(k)(?i:\\1)", &["k", "K", "\u{212a}", "x"]),
        (
            "(k|S|\u{17f})(?i:\\1)",
            &["k", "K", "\u{212a}", "s", "\u{17f}"],
        ),
        ("(\u{212a}k|K)(?i:\\1)", &["k", "K", "\u{212a}"]),
        (
            "(\u{e9}|\u{3c3})(?i:\\1)",
            &["\u{e9}", "\u{c9}", "e", "\u{3a3}", "\u{3c2}"],
        ),
        ("(i|I|\u{130})(?i:\\1)", &["i", "I", "\u{130}", "\u{131}"]),
    ];
    for (pattern, chars) in restrict {
        for ucp in [false, true] {
            let seen = agree_utf(pattern, ucp, EXTRA_CASELESS_RESTRICT, chars, 4);
            assert!(
                seen.caseless > 0 && seen.unicode_go > 0 && seen.set_fail > 0,
                "{pattern:?}: {seen:?}"
            );
        }
    }
    // The Kelvin sign is three bytes and `k` one: without the restriction
    // the texts' lengths differ, with it they never do here.
    let seen = agree_utf(
        "(k)(?i:\\1)",
        false,
        EXTRA_CASELESS_RESTRICT,
        &["k", "\u{212a}"],
        3,
    );
    assert!(seen.unicode_len == 0 && seen.set_fail > 0, "{seen:?}");
    // UCP mode without UTF: characters are code units.
    let seen = agree(b"(?i)([ab])\\1", crate::options::UCP, b"aAbB", 4);
    assert!(seen.unicode_go > 0 && seen.set_fail > 0, "{seen:?}");
    // Duplicate names, compared caselessly in UTF mode.
    let mut co = CompileOptions::with_options(crate::options::UTF);
    co.extra_options = 0;
    let pieces: [&[u8]; 3] = [b"a", "\u{212a}".as_bytes(), b"k"];
    let seen = agree_on(
        b"(?J)(?:(?<n>a)|(?<n>k))(?i:\\k<n>)",
        &co,
        subjects_of(&pieces, 4),
    );
    assert!(seen.list > 0 && seen.unicode_go > 0, "{seen:?}");
}

// VS-refc (#2201): a reference under an inline `(?r)` carries its own case
// options (`Inst::BackrefCaseless`), which the state model reads in place
// of the program's: in UTF or UCP mode `k` and the Kelvin sign no longer
// match each other, outside both the tables compare units as before.
#[test]
fn own_case_backrefs_answer_as_the_state_model() {
    let utf: [(&str, &[&str]); 3] = [
        ("(?i)(k)(?r:\\1)", &["k", "K", "\u{212a}", "x"]),
        ("(?i)(k|\u{212a}) (?r:\\1)", &["k", "K", "\u{212a}", " "]),
        ("(?i)(k|s)(?r)\\1", &["k", "K", "\u{212a}", "s", "\u{17f}"]),
    ];
    for (pattern, chars) in utf {
        for ucp in [false, true] {
            let seen = agree_utf(pattern, ucp, 0, chars, 4);
            assert!(
                seen.own > 0 && seen.unicode_go > 0 && seen.set_fail > 0,
                "{pattern:?}: {seen:?}"
            );
        }
    }
    // Restricted where the program is not: the Kelvin sign's text never
    // matches `k`'s, so the two lengths never differ.
    let seen = agree_utf("(?i)(k)(?r:\\1)", false, 0, &["k", "\u{212a}"], 3);
    assert!(seen.own > 0 && seen.unicode_len == 0, "{seen:?}");
    // And unrestricted where the program is: they match again.
    let seen = agree_utf(
        "(?i)(k)(?-r:\\1)",
        false,
        EXTRA_CASELESS_RESTRICT,
        &["k", "\u{212a}"],
        3,
    );
    assert!(seen.own > 0 && seen.unicode_len > 0, "{seen:?}");
    // Outside UTF and UCP mode, through the tables.
    let seen = agree(b"(?i)([ab])(?r:\\1)", 0, b"aAbB", 4);
    assert!(
        seen.own > 0 && seen.set_go > 0 && seen.set_fail > 0,
        "{seen:?}"
    );
}

/// `spec::specified_cv`'s kinds, roughly, with the caseless references
/// of VS-ref-i (`spec::refi_inst`) and VS-ref-iU (`spec::refu_inst`),
/// the conditions on the capture state of VS-cond (`spec::cond_inst`)
/// and the counted groups' tests and empty-iteration checks of VS-count
/// (`spec::count_inst`): `None` if every instruction is one, else the
/// first that is not.
fn cv_kinds(p: &Program<u8>) -> Option<String> {
    (0..p.insts.len()).find_map(|k| cv_kinds_at(p, k))
}

/// [`cv_kinds`] of the instruction at `k`: `None` if it is of the kinds,
/// else what it is.
fn cv_kinds_at(p: &Program<u8>, k: usize) -> Option<String> {
    use crate::linear::native::btenc::{look_g_x, look1_x};
    use crate::linear::native::btscope::verb_kind_x;
    // The unit items; since VS-prop a property that converts
    // (`spec_prop::prop_local`), and since VS-cset a caseless set.
    let unit = unit_item;
    {
        let inst = &p.insts[k];
        let ok = match inst {
            Inst::Literal(_)
            | Inst::Assert(_)
            | Inst::WordBoundary { .. }
            | Inst::UcpWordBoundary { .. }
            | Inst::Jump(_)
            | Inst::Split { .. }
            | Inst::Fail
            | Inst::Match
            | Inst::RegSet { .. }
            | Inst::RegIncr { .. }
            | Inst::RegSavePos { .. }
            | Inst::Save(_)
            | Inst::Capture { .. }
            | Inst::SetStart
            | Inst::AtomicStart
            | Inst::AtomicEnd
            | Inst::LookEnd => true,
            i if unit(i) => true,
            Inst::RepeatOne { .. } => p.insts.get(k + 1).is_some_and(unit),
            // Caseless or not (`spec::ref_case_ok`), or with its own case
            // options (VS-refc, `spec_refc::refc_inst`).
            Inst::Backref { .. } | Inst::BackrefList { .. } | Inst::BackrefCaseless { .. } => true,
            Inst::LookStart { .. } => look1_x(p, k) || look_g_x(p, k),
            Inst::Verb { .. } => verb_kind_x(p, k) != 0,
            // A condition on the capture state (VS-cond, `spec::cond_inst`).
            Inst::Cond {
                cond: Condition::Group(_) | Condition::GroupList(_),
                ..
            } => true,
            // A counted group's test or an empty-iteration check
            // (VS-count, `spec::count_inst`).
            Inst::Repeat { .. } | Inst::NullCheck { .. } => true,
            _ => false,
        };
        if !ok {
            if let Inst::Cond { cond, .. } = inst {
                // A recursion condition (VS-cond leaves them out).
                let d = format!("{cond:?}");
                return Some(format!(
                    "Cond<{}>",
                    d.split(|c: char| !c.is_alphanumeric()).next().unwrap_or("")
                ));
            }
            let d = format!("{inst:?}");
            return Some(
                d.split(|c: char| !c.is_alphanumeric())
                    .next()
                    .unwrap_or("")
                    .to_string(),
            );
        }
    }
    None
}

// The census VS-ref-i and VS-ref-iU ask for: of the programs of
// testinput1, 2, 4 and 5 with a caseless backreference, how many outside
// UTF and UCP mode and how many in them, how many of each of
// `spec::specified_cv`'s kinds (all their caseless references
// `spec::refi_inst`'s or `spec::refu_inst`'s), and what keeps the rest
// out; and of those in them, how many under CASELESS_RESTRICT (#1436).
// testinput4 and 5 are UTF's.
#[test]
fn refi_census() {
    use crate::options::{CASELESS, DOTALL, DUPNAMES, EXTENDED, MULTILINE, UCP, UTF};
    use std::collections::BTreeMap;
    let (mut total, mut fold, mut kept) = (0, 0, 0);
    let (mut unicode, mut kept_u) = (0, 0);
    let (mut restrict, mut kept_r) = (0, 0);
    let mut refused: BTreeMap<String, usize> = BTreeMap::new();
    let mut refused_u: BTreeMap<String, usize> = BTreeMap::new();
    for file in [1, 2, 4, 5] {
        let tf = cg_pcre2_testdata::load(file).unwrap();
        'block: for block in &tf.blocks {
            let (Ok(pattern), Ok(mods)) = (&block.pattern, &block.modifiers) else {
                continue;
            };
            let (mut options, mut extra) = (0, 0);
            for m in mods {
                if m.name == "caseless_restrict" {
                    extra = if m.off { 0 } else { EXTRA_CASELESS_RESTRICT };
                    continue;
                }
                let bit = match m.name {
                    "caseless" => CASELESS,
                    "multiline" => MULTILINE,
                    "dotall" => DOTALL,
                    "extended" => EXTENDED,
                    "dupnames" => DUPNAMES,
                    "utf" => UTF,
                    "ucp" => UCP,
                    _ => continue 'block,
                };
                if m.off {
                    options &= !bit;
                } else {
                    options |= bit;
                }
            }
            let mut co = CompileOptions::with_options(options);
            co.extra_options = extra;
            let Ok(re) = Regex::new_tiered_up(pattern, &co) else {
                continue;
            };
            let Some(vm) = re.program().vm() else {
                continue;
            };
            let p: &Program<u8> = vm;
            if !p.insts.iter().any(|i| {
                matches!(
                    i,
                    Inst::Backref { caseless: true, .. }
                        | Inst::BackrefList { caseless: true, .. }
                        | Inst::BackrefCaseless { .. }
                        | Inst::BackrefListCaseless { .. }
                )
            }) {
                continue;
            }
            total += 1;
            let (count, kept_n, out) = if p.utf || p.ucp {
                (&mut unicode, &mut kept_u, &mut refused_u)
            } else {
                (&mut fold, &mut kept, &mut refused)
            };
            *count += 1;
            let restricted = (p.utf || p.ucp) && extra != 0;
            restrict += usize::from(restricted);
            match cv_kinds(p) {
                None => {
                    *kept_n += 1;
                    kept_r += usize::from(restricted);
                }
                Some(kind) => *out.entry(kind).or_default() += 1,
            }
        }
    }
    eprintln!(
        "refi census: {total} programs with a caseless backreference; {fold} outside UTF and UCP mode, \
         {kept} of specified_cv's kinds, refused: {refused:?}; {unicode} in UTF or UCP mode, {kept_u} of \
         specified_cv's kinds, refused: {refused_u:?}; of those {restrict} under CASELESS_RESTRICT, \
         {kept_r} of specified_cv's kinds"
    );
    assert!(kept > 0 && kept <= fold && kept_u > 0 && kept_u <= unicode && fold + unicode == total);
    assert!(kept_r > 0 && kept_r <= restrict && restrict <= unicode);
}

#[test]
fn conditions_answer_as_the_state_model() {
    // VS-cond: `(?(n)` and `(?(<name>)`, relative or not, into the "yes"
    // branch where the group is set and the "no" branch (or past the
    // group) where it is not.
    for pattern in [
        &b"(?:(a)|b)(?(1)A|B)"[..],
        b"(a)?(?(1)b|c)",
        b"(a)?(?(1)b)c",
        b"(a)?(?(-1)b|c)",
        b"(?<n>a)?(?(<n>)b|c)",
        b"(a)?b(?(1)\\1|c)",
    ] {
        let seen = agree(pattern, 0, b"abcAB", 5);
        assert!(
            seen.cond_yes > 0 && seen.cond_no > 0,
            "{:?}: {seen:?}",
            String::from_utf8_lossy(pattern)
        );
    }
    // A forward reference, never set when the condition runs.
    let seen = agree(b"(?(+1)a|b)(c)?", 0, b"abc", 5);
    assert!(seen.cond_no > 0 && seen.cond_yes == 0, "{seen:?}");
    // A duplicated name: true when any group of the list is set.
    for pattern in [
        &b"(?J)(?:(?<n>a)|(?<n>b))?(?(<n>)c|d)"[..],
        b"(?J)(?<n>a)?(?<n>b)?(?(<n>)c|d)",
    ] {
        let seen = agree(pattern, 0, b"abcd", 5);
        assert!(
            seen.cond_list > 0 && seen.cond_yes > 0 && seen.cond_no > 0,
            "{:?}: {seen:?}",
            String::from_utf8_lossy(pattern)
        );
    }
}

#[test]
fn assertion_conditions_answer_as_the_state_model() {
    // VS-look-cond: `(?(?=..)`, `(?(?!..)`, `(?(?<=..)` and `(?(?<!..)`,
    // with and without a "no" branch; a body that matches, fails, or
    // backtracks inside before it matches; captures it sets kept, its
    // `\K` put back; a lookbehind too near the subject's start.
    for pattern in [
        &b"(?(?=a)ab|bc)"[..],
        b"(?(?!a)b|ac)",
        b"(?(?=ab)a)b",
        b"(?:x|)(?(?<=a)b|c)",
        b"(?:x|)(?(?<!a)b|c)",
        b"(?(?<=ab)c|[a-x])",
        b"(?(?=(a))a\\1|b)",
        b"(?(?!(a)b)a|\\1b)",
        b"(?(?=a|ab)a[a-x]|c)",
        b"(?(?=a++b)a|c)",
        b"(?(?=(a|b)c)[a-x]c|[a-x])(?:\\1|)",
        b"(?:(?(?=a)a|b))+c",
        b"(?:a|b)(?(?<=(a))b|c)(?:\\1|x)",
    ] {
        let seen = agree(pattern, 0, b"abcx", 5);
        assert!(
            seen.lc_matched > 0 && seen.lc_failed > 0,
            "{:?}: {seen:?}",
            String::from_utf8_lossy(pattern)
        );
    }
    let seen = agree(b"(?(?<=ab)c|[a-x])", 0, b"abc", 4);
    assert!(seen.lc_short > 0, "{seen:?}");
    // An unnamed verb in a condition's body stops at the condition's
    // mark, of either sign (`verbs::look_stops`): testinput2's
    // `(?(?=b(*SKIP)a)bn|bnn)`, testinput1's negative ones and its
    // `(*THEN)` in a condition (`^(?(?=a(*THEN)b)ab|ac)`, unanchored
    // here: the transcription has no `^`).
    for pattern in [
        &b"(?(?=b(*SKIP)a)bn|bnn)"[..],
        b"(?(?=b(*PRUNE)a)bn|bnn)",
        b"(?(?=b(*COMMIT)a)bn|bnn)",
        b"(?(?!b(*SKIP)a)bn|bnn)",
        b"(?(?!b(*PRUNE)a)bn|bnn)",
        b"(?(?!b(*COMMIT)a)bn|bnn)",
        b"(?(?=a(*THEN)b)ab|ac)",
    ] {
        let seen = agree(pattern, 0, b"abcn", 4);
        assert!(
            seen.lc_verb > 0,
            "{:?}: {seen:?}",
            String::from_utf8_lossy(pattern)
        );
    }
    // `\K` in an assertion needs EXTRA_ALLOW_LOOKAROUND_BSK.
    let mut co = CompileOptions::with_options(0);
    co.extra_options = crate::options::EXTRA_ALLOW_LOOKAROUND_BSK;
    let seen = agree_on(b"(?(?=a\\Kb)a[a-x]|c)", &co, subjects(b"abc", 4));
    assert!(seen.lc_start > 0, "{seen:?}");
}

#[test]
fn accept_answers_as_the_state_model() {
    use crate::options::EXTRA_ALLOW_LOOKAROUND_BSK;
    let what = |p: &[u8], seen: &Seen| format!("{:?}: {seen:?}", String::from_utf8_lossy(p));
    // VS-accept at the top level: the match, the groups open at the verb
    // closed (testinput1's `(A (A|B(*ACCEPT)|C) D)(E)`), and a branch
    // that accepts before another that would match longer.
    for pattern in [
        &b"(a(a|b(*ACCEPT)|c)d)(e)"[..],
        b"(?:a(*ACCEPT)|ab)c",
        b"(?:a(b(*ACCEPT)c)|ab)d",
        b"(?:(a)|b)(*ACCEPT)c",
    ] {
        let seen = agree(pattern, 0, b"abcde", 4);
        assert!(seen.acc_match > 0, "{}", what(pattern, &seen));
    }
    // An empty match `NOTEMPTY` or `NOTEMPTY_ATSTART` forbids
    // backtracks; under `ENDANCHORED` an `(*ACCEPT)` short of the end ends
    // the attempt with no match, where `Match` backtracks.
    let co = CompileOptions::with_options(0);
    for (flags, pattern) in [
        (
            ExecFlags {
                notempty: true,
                ..ExecFlags::default()
            },
            &b"(?:(*ACCEPT)|a)b"[..],
        ),
        (
            ExecFlags {
                notempty_atstart: true,
                ..ExecFlags::default()
            },
            b"(?:(*ACCEPT)|a)b",
        ),
        (
            ExecFlags {
                endanchored: true,
                ..ExecFlags::default()
            },
            b"(?:a(*ACCEPT)|ab)b?",
        ),
    ] {
        let seen = agree_flags(pattern, &co, subjects(b"ab", 4), &flags);
        if flags.endanchored {
            assert!(
                seen.acc_end > 0 && seen.acc_match > 0,
                "{}",
                what(pattern, &seen)
            );
        } else {
            assert!(seen.acc_empty > 0, "{}", what(pattern, &seen));
        }
    }
    // In a lookaround: a positive one holds and goes on at its start, a
    // negative one fails; a lookbehind; captures set in the body kept; a
    // `(*ACCEPT)` in a group of alternatives inside the body
    // (testinput1's `^(?=a(*ACCEPT)b)`, unanchored here).
    for (pattern, neg) in [
        (&b"(?=a(*ACCEPT)b)[a-x]"[..], false),
        (b"(?=(a)(*ACCEPT))[a-x](?:\\1|c)", false),
        (b"(?=a(?:b(*ACCEPT)|c)d)[a-x]+", false),
        (b"(?:a|b)(?<=a(*ACCEPT))c", false),
        (b"(?!a(*ACCEPT)b)[a-x]", true),
        (b"(?!(a)(*ACCEPT)|b)[a-x]", true),
    ] {
        let seen = agree(pattern, 0, b"abcd", 4);
        let n = if neg {
            seen.acc_look_neg
        } else {
            seen.acc_look
        };
        assert!(n > 0, "{}", what(pattern, &seen));
    }
    // The match start a `\K` in the body moved is put back.
    let mut co = CompileOptions::with_options(0);
    co.extra_options = EXTRA_ALLOW_LOOKAROUND_BSK;
    let seen = agree_on(b"(?=a\\K(*ACCEPT))[a-x]", &co, subjects(b"abc", 3));
    assert!(seen.acc_look > 0 && seen.acc_start > 0, "{seen:?}");
    // In an assertion condition's body (VS-look-cond).
    for pattern in [&b"(?(?=a(*ACCEPT)b)ac|bc)"[..], b"(?(?!a(*ACCEPT)b)bc|ac)"] {
        let seen = agree(pattern, 0, b"abc", 4);
        assert!(seen.acc_cond > 0, "{}", what(pattern, &seen));
    }
    // In a recursion: back through the called group's end, the choice
    // points made inside it cut (testinput1's
    // `(?:(?1)|B)(A(*ACCEPT)XX|C)D`), and a return whose `(*ACCEPT)` is
    // inside a recursion called from a lookahead.
    for pattern in [
        &b"(?:(?1)|b)(a(*ACCEPT)bb|c)d"[..],
        b"(a(*ACCEPT)b|c(?1))d",
        b"(?:(?1)|c)(a(?:b|)(*ACCEPT)d|b)c",
        b"(?=(?1))[a-x](a(*ACCEPT)b|c)",
    ] {
        let seen = agree(pattern, 0, b"abcd", 5);
        assert!(seen.acc_ret > 0, "{}", what(pattern, &seen));
    }
}

// VS-accept-c (#1769): the census's 7 programs with an `(*ACCEPT)` inside
// a called group, which `specified_cv` now admits, answer as the state
// model's mirror does, each with a chain map and each returning through
// a call at least once; and so do the shapes of #239 and #864 (an
// `(*ACCEPT)` in a group inside an atomic lookahead, called from outside
// it), where libpcre2 10.49 leaks -999 and the port ends the call.
#[test]
fn accept_in_calls_answer_as_the_state_model() {
    use crate::options::EXTENDED;
    let what = |p: &[u8], seen: &Seen| format!("{:?}: {seen:?}", String::from_utf8_lossy(p));
    for (pattern, options, alphabet, max) in [
        (&b"(?:(?1)|B)(A(*ACCEPT)XX|C)D"[..], 0, &b"ABCDX"[..], 5),
        (b"(?1)(?:(b(*ACCEPT))){0}", 0, b"bc", 3),
        (b"(?1)(?:(b(*ACCEPT))){0}c", 0, b"bc", 3),
        (b"(?1)(?:((*ACCEPT))){0}c", 0, b"bc", 3),
        (b"(?1)c(?(DEFINE)((*ACCEPT)b))", 0, b"bc", 3),
        // testinput2's `^ (?(DEFINE) (..(*ACCEPT)|...) ) (?1)$` and
        // `(?1)#(?(DEFINE)(a(.(*ACCEPT).)b))`, without the anchors and
        // with classes for the dots, which the mirror does not model.
        (
            b"(?(DEFINE) ([ab][ab](*ACCEPT)|[ab][ab][ab]) ) (?1)",
            EXTENDED,
            b"ab",
            4,
        ),
        (b"(?1)#(?(DEFINE)(a([ab#](*ACCEPT)[ab#])b))", 0, b"ab#", 5),
        // #239's atomic shape, and #864's `(?=..(a(b(*ACCEPT))))(?2)`
        // with classes for the dots.
        (b"(?1)(?=(b(*ACCEPT)))", 0, b"bx", 3),
        (b"(?=[abx][abx](a(b(*ACCEPT))))(?2)", 0, b"abx", 4),
    ] {
        let re = Regex::new(pattern, &CompileOptions::with_options(options)).unwrap();
        let p: &Program<u8> = re.program().vm().unwrap();
        assert!(
            chain_map(p).is_some(),
            "{:?}",
            String::from_utf8_lossy(pattern)
        );
        let seen = agree(pattern, options, alphabet, max);
        assert!(seen.acc_ret > 0, "{}", what(pattern, &seen));
    }
}

// The census VS-accept asks for: of the programs of testinput1, 2, 4 and
// 5 with an `(*ACCEPT)`, how many have only unnamed ones
// (`spec::accept_at`), and how many are of `spec::specified_cv`'s kinds
// with them admitted (recursion and `spec::look_c_at` conditions
// counted as admitted too), how many of those are memo-planned or in UTF
// mode, and what keeps the rest out. Those with no recursion are the ones
// `specified_cv` admitted first (`spec::accept_inst`, #1558's second
// slice); since VS-accept-c (#1769) it admits those with recursion too
// that have a chain map (`spec::rec_ready`).
#[test]
fn accept_census() {
    use crate::options::{CASELESS, DOTALL, EXTENDED, MULTILINE, UCP, UTF};
    use std::collections::BTreeMap;
    let (mut total, mut taken, mut kept, mut memo, mut utf) = (0, 0, 0, 0, 0);
    let (mut rec, mut rec_chained) = (0, 0);
    let mut rec_list: Vec<(u32, String, u32)> = Vec::new();
    let mut per_file: BTreeMap<u32, (usize, usize, usize)> = BTreeMap::new();
    let mut blocked: BTreeMap<String, usize> = BTreeMap::new();
    for file in [1, 2, 4, 5] {
        let tf = cg_pcre2_testdata::load(file).unwrap();
        'block: for block in &tf.blocks {
            let (Ok(pattern), Ok(mods)) = (&block.pattern, &block.modifiers) else {
                continue;
            };
            let mut options = 0;
            for m in mods {
                let bit = match m.name {
                    "caseless" => CASELESS,
                    "multiline" => MULTILINE,
                    "dotall" => DOTALL,
                    "extended" => EXTENDED,
                    "utf" => UTF,
                    "ucp" => UCP,
                    _ => continue 'block,
                };
                if m.off {
                    options &= !bit;
                } else {
                    options |= bit;
                }
            }
            let Ok(re) = Regex::new(pattern, &CompileOptions::with_options(options)) else {
                continue;
            };
            let Some(vp) = re.program().vm() else {
                continue;
            };
            let p: &Program<u8> = vp;
            let accepts: Vec<usize> = (0..p.insts.len())
                .filter(|&k| {
                    matches!(
                        p.insts[k],
                        Inst::Verb {
                            verb: Verb::Accept,
                            ..
                        }
                    )
                })
                .collect();
            if accepts.is_empty() {
                continue;
            }
            total += 1;
            let e = per_file.entry(file).or_default();
            e.0 += 1;
            if !accepts
                .iter()
                .all(|&k| matches!(p.insts[k], Inst::Verb { name: None, .. }))
            {
                *blocked.entry("Accept<named>".to_string()).or_default() += 1;
                continue;
            }
            taken += 1;
            e.1 += 1;
            let rest = (0..p.insts.len()).find_map(|k| {
                if accepts.contains(&k)
                    || look_c(p, k).is_some()
                    || matches!(p.insts[k], Inst::Recurse { .. } | Inst::GroupEnd { .. })
                {
                    None
                } else {
                    cv_kinds_at(p, k)
                }
            });
            match rest {
                None => {
                    kept += 1;
                    e.2 += 1;
                    if p.insts
                        .iter()
                        .any(|i| matches!(i, Inst::Recurse { .. } | Inst::GroupEnd { .. }))
                    {
                        rec += 1;
                        rec_list.push((
                            file,
                            String::from_utf8_lossy(pattern).into_owned(),
                            options,
                        ));
                        // VS-accept-c: admitted with a chain map
                        // (`spec::rec_ready`), whose call rule now also
                        // asks of the `GroupEnd` an `(*ACCEPT)` returns
                        // through (`levels::acc_ret_ok`).
                        if chain_map(p).is_some() {
                            rec_chained += 1;
                        } else {
                            *blocked.entry("Recurse<unchained>".to_string()).or_default() += 1;
                        }
                    }
                    if vp.memo_plan().points() != 0 {
                        memo += 1;
                    }
                    if p.utf {
                        utf += 1;
                    }
                }
                Some(f) => *blocked.entry(f).or_default() += 1,
            }
        }
    }
    let admitted = kept - rec + rec_chained;
    eprintln!(
        "(*ACCEPT) programs {total}, all unnamed {taken}, of specified_cv's kinds with them {kept} (memo-planned {memo}, UTF {utf}, with recursion {rec}, of those chained {rec_chained}, so admitted {admitted}); per file (total, unnamed, kinds) {per_file:?}; blocked {blocked:?}; with recursion {rec_list:?}",
    );
    assert!(kept > 0 && memo <= kept && kept <= taken && taken <= total);
    // VS-accept-c (#1769): the 7 with recursion are admitted too.
    assert_eq!((kept, rec, rec_chained, admitted), (29, 7, 7, 29));
}

#[test]
fn script_runs_answer_as_the_state_model() {
    let what = |p: &str, seen: &Seen| format!("{p:?}: {seen:?}");
    // UTF mode, where a run can fail: Latin and Greek letters, ASCII and
    // Arabic-Indic digits, Common punctuation and an Inherited combining
    // mark, each read by a class (`.` is not modelled).
    let chars = ["a", "b", "\u{3b1}", "1", "\u{663}", "!", "\u{300}"];
    // Two classes that take the same characters, so that two in a row do
    // not become one repeat (a `RepeatOne` other than a possessive one is
    // not modelled).
    let (x, y) = ("[!-\\x{ffff}]", "[!-\\x{fffe}]");
    for pattern in [
        format!("(*sr:{x}{y})"),
        // A failed check backtracks into the body, to the shorter branch.
        format!("(*sr:{x}{y}|{x})"),
        format!("(*script_run:{x}(?:{y}{x}|{y}))(?:!|)"),
        // The check reads from its own register, not the match start.
        format!("{x}(*sr:{y}{x}|{y})"),
        format!("(*sr:{x}(*sr:{y}{x}|{y}))"),
        // The atomic form: a failed check does not backtrack into the
        // body (`RegSavePos; AtomicStart; ..; AtomicEnd; ScriptRun`).
        format!("(*asr:{x}{y}|{x})"),
        format!("(*atomic_script_run:(?:{x}{y}|{x}){y})"),
    ] {
        let seen = agree_utf(&pattern, false, 0, &chars, 3);
        assert!(
            seen.sr_pass > 0 && seen.sr_fail > 0,
            "{}",
            what(&pattern, &seen)
        );
        if pattern.contains("(*a") {
            assert!(seen.atomic_end > 0, "{}", what(&pattern, &seen));
        }
    }
    // An empty run passes without reading.
    let pattern = "(*sr:a|)b".to_string();
    let seen = agree_utf(&pattern, false, 0, &chars, 3);
    assert!(seen.sr_empty > 0, "{}", what(&pattern, &seen));
    // Outside UTF mode every Latin-1 unit is Latin or Common, so 8-bit
    // runs pass.
    let seen = agree(
        b"(*sr:[a-z\\xb5\\xd7][a-z\\xb5\\xd6\\xd7]|[a-z])",
        0,
        b"a\xb5\xd7",
        3,
    );
    assert!(seen.sr_pass > 0 && seen.sr_fail == 0, "{seen:?}");
}

// The census VS-sr asks for (#1600): of the programs of testinput1, 2, 4
// and 5 with a script run's check, how many are of `spec::specified_cv`'s
// kinds with it admitted, how many of those are memo-planned (none: a
// script run excludes the memo, `vm::memo::excludes`) or in UTF mode, and
// what keeps the rest out. Those with no recursion are the ones
// `specified_cv` admits (`spec::sr_inst`, #1600's second slice).
#[test]
fn sr_census() {
    use crate::options::{CASELESS, DOTALL, EXTENDED, MULTILINE, UCP, UTF};
    use std::collections::BTreeMap;
    let (mut total, mut kept, mut memo, mut utf) = (0, 0, 0, 0);
    let mut rec = 0;
    let mut per_file: BTreeMap<u32, (usize, usize)> = BTreeMap::new();
    let mut blocked: BTreeMap<String, usize> = BTreeMap::new();
    for file in [1, 2, 4, 5] {
        let tf = cg_pcre2_testdata::load(file).unwrap();
        'block: for block in &tf.blocks {
            let (Ok(pattern), Ok(mods)) = (&block.pattern, &block.modifiers) else {
                continue;
            };
            let mut options = 0;
            for m in mods {
                let bit = match m.name {
                    "caseless" => CASELESS,
                    "multiline" => MULTILINE,
                    "dotall" => DOTALL,
                    "extended" => EXTENDED,
                    "utf" => UTF,
                    "ucp" => UCP,
                    _ => continue 'block,
                };
                if m.off {
                    options &= !bit;
                } else {
                    options |= bit;
                }
            }
            let Ok(re) = Regex::new(pattern, &CompileOptions::with_options(options)) else {
                continue;
            };
            let Some(vp) = re.program().vm() else {
                continue;
            };
            let p: &Program<u8> = vp;
            if !p.insts.iter().any(|i| matches!(i, Inst::ScriptRun { .. })) {
                continue;
            }
            total += 1;
            let e = per_file.entry(file).or_default();
            e.0 += 1;
            let rest = (0..p.insts.len()).find_map(|k| {
                if matches!(p.insts[k], Inst::ScriptRun { .. }) {
                    None
                } else {
                    cv_kinds_at(p, k)
                }
            });
            match rest {
                None => {
                    kept += 1;
                    e.1 += 1;
                    if p.insts
                        .iter()
                        .any(|i| matches!(i, Inst::Recurse { .. } | Inst::GroupEnd { .. }))
                    {
                        rec += 1;
                    }
                    if vp.memo_plan().points() != 0 {
                        memo += 1;
                    }
                    if p.utf {
                        utf += 1;
                    }
                }
                Some(f) => *blocked.entry(f).or_default() += 1,
            }
        }
    }
    eprintln!(
        "script-run programs {total}, of specified_cv's kinds with them {kept} (memo-planned {memo}, UTF {utf}, with recursion {rec}, so admitted {}); per file (total, kinds) {per_file:?}; blocked {blocked:?}",
        kept - rec
    );
    assert!(kept > 0 && memo == 0 && kept <= total);
    assert!(rec < kept);
}

#[test]
fn ext_graphemes_answer_as_the_state_model() {
    let what = |p: &str, seen: &Seen| format!("{p:?}: {seen:?}");
    // Two `\X` with a capture between them, so that they do not become
    // one repeat (a `RepeatOne` other than a possessive one is not
    // modelled), and alternatives that backtrack past a cluster.
    let patterns = [
        "\\X",
        "\\X()\\X",
        "(?:\\X()\\X|\\X)a",
        "(\\X)(?:\\X|)\u{300}",
        "a(?:\\X|)()\\X",
    ];
    // UTF mode: an ASCII letter, CR, LF, a control, Extend (a combining
    // grave accent), SpacingMark, Prepend, the Hangul L, V, T, LV and LVT,
    // ZWJ, an Extended_Pictographic and two Regional_Indicators.
    let chars = [
        "a",
        "\r",
        "\n",
        "\u{1}",
        "\u{300}",
        "\u{903}",
        "\u{600}",
        "\u{1100}",
        "\u{1161}",
        "\u{11a8}",
        "\u{ac00}",
        "\u{ac01}",
        "\u{200d}",
        "\u{1f600}",
        "\u{1f1e6}",
        "\u{1f1e7}",
    ];
    for pattern in patterns {
        let seen = agree_utf(pattern, false, 0, &chars, 3);
        assert!(
            seen.xg_go > 0 && seen.xg_long > 0 && seen.xg_fail > 0,
            "{}",
            what(pattern, &seen)
        );
    }
    // Runs of Regional_Indicators, pairing only after an even count, and
    // ZWJ joining an Extended_Pictographic only after another one (with
    // Extend between).
    let chars = [
        "\u{1f1e6}",
        "\u{1f1e7}",
        "a",
        "\u{300}",
        "\u{200d}",
        "\u{1f600}",
    ];
    for pattern in ["\\X", "\\X()\\X", "(?:\\X()\\X|\\X)a"] {
        let seen = agree_utf(pattern, false, 0, &chars, 5);
        assert!(
            seen.xg_go > 0 && seen.xg_long > 0 && seen.xg_fail > 0 && seen.xg_ri_odd > 0,
            "{}",
            what(pattern, &seen)
        );
    }
    // Outside UTF mode each unit is a character: CR LF, a control, the
    // Latin-1 copyright sign (Extended_Pictographic) and soft hyphen,
    // and a high unit.
    for pattern in [b"\\X".as_slice(), b"\\X()\\X", b"(?:\\X()\\X|\\X)a"] {
        let seen = agree(pattern, 0, b"\r\na\x01\xa9\xad\xff", 4);
        assert!(
            seen.xg_go > 0 && seen.xg_long > 0 && seen.xg_fail > 0,
            "{:?}: {seen:?}",
            String::from_utf8_lossy(pattern)
        );
    }
}

/// VS-lbu (#1826): zero-length lookbehinds in UTF mode, which the state
/// model runs as groups (`spec_lbu::behind_ok`), answer as the VM: a word
/// boundary's (`^` is not modelled), positive and negative, beside a
/// backreference or a condition (which `agree` asks for), and a
/// lookahead inside one, over ASCII and wide characters.
#[test]
fn utf_zero_length_lookbehinds_answer_as_the_state_model() {
    let chars = ["a", "b", " ", "\u{3b1}", "\u{e9}"];
    for pattern in [
        "(?<!\\b)(a)\\1",
        "(\\w)(?<=\\b)\\1",
        "(?<!\\b)(?:(a)|b)(?(1)\\w|b)",
        "(\\w)(?<=(?=b\\w)|(?=\u{3b1}\\w))(?:\\w)\\1?",
        "(a|\u{3b1})(?<!(?=\u{e9}\\w))\\X",
    ] {
        let seen = agree_utf(pattern, false, 0, &chars, 4);
        assert!(
            seen.lbu_open > 0 && seen.lbu_end > 0,
            "{pattern:?}: {seen:?}"
        );
    }
}

/// VS-lbu-c (#1826 slice C): lookbehinds of a length in UTF mode, which
/// the transcription walks back by characters (`spec_lbu::behind_u`),
/// answer as the VM: a capture inside one, positive and negative, a
/// length of one and of two characters, over ASCII and wide characters.
#[test]
fn utf_lookbehind_groups_answer_as_the_state_model() {
    let chars = ["a", "b", " ", "\u{3b1}", "\u{e9}"];
    for pattern in [
        "(?<=([^x]))\\1",
        "(?<=(\\w))b\\1?",
        "(\\w)(?<!\u{3b1}\\w)\\1",
        "(?<=([^x])([^x]))\\2\\1",
        "(?<!(a))(\\w)\\2",
    ] {
        let seen = agree_utf(pattern, false, 0, &chars, 4);
        assert!(
            seen.lbu_open > 0 && seen.lbu_end > 0,
            "{pattern:?}: {seen:?}"
        );
    }
}

#[test]
fn utf_variable_lookbehinds_answer_as_the_state_model() {
    // VS-vlb-u (#1967): variable-length lookbehinds in UTF mode, walked
    // back by characters for the longest length and retried a character
    // later (`spec_vlbu::vlb_walk`, `vlb_next`), answer as the VM over
    // every subject of up to four of these characters, multibyte ones
    // among them. The patterns are testinput4's and testinput5's (#1967's
    // census) and shapes beside them, with their item repeats written as
    // groups (the transcription models only possessive item repeats):
    // `\d{2,3}` as `\d\d(?:\d|)`, `b?` as `(b|)`.
    let chars = [
        "a", "b", "c", "d", "1", "2", " ", "l", "X", "\u{e1}", "\u{3b1}",
    ];
    // A body of five to eight characters, over longer subjects of fewer
    // characters.
    let long = ["b", "c", "d", "X", "\u{e1}"];
    for (pattern, alphabet, max, retried) in [
        ("(?<=\\d\\d(?:\\d|)|\u{e1}BC)X", &chars[..], 4, true),
        ("(?<=\u{e1}(?:(b|)c){3}d)X", &long[..], 7, true),
        ("(?<!(|l ))", &chars[..], 4, false),
        ("(?<=(?:\u{e1}|)ab)X", &chars[..], 4, true),
        ("(?<!(?:\u{3b1}|)b)c", &chars[..], 4, true),
        ("(?<=(a|\u{e1}\u{3b1}))\\1", &chars[..], 4, true),
    ] {
        let seen = agree_utf(pattern, false, 0, alphabet, max);
        assert!(
            seen.vlb_open > 0 && seen.vlb_end > 0 && (!retried || seen.vlb_retry > 0),
            "{pattern:?}: {seen:?}"
        );
    }
}

#[test]
fn non_atomic_lookarounds_answer_as_the_state_model() {
    // testinput2's non-atomic lookarounds (VS-napl, its lines 6154-6284),
    // in the forms `spec_napl::napl_prog` admits: no atomic, negative or
    // conditional lookaround beside them (`no_look_g`), no verb, no
    // `(*ACCEPT)`, no recursion, and lookbehinds of one length. The
    // transcription models only possessive item repeats and leaves `.`
    // out, so testinput2's `.*` and `.*?` are written as group repeats and
    // its `.` as a class here. Each answers as the VM over every subject,
    // with the body entered, ended with its choices kept
    // (`spec_napl::closed_mark`), and backtracked into.
    let patterns: [&[u8]; 9] = [
        // `/(*napla:a|(.))\1\1/`, and in the `(?*` form.
        b"(*napla:a|([^x]))\\1\\1",
        b"(?*a|([^x]))\\1\\1",
        // `/(*napla:abc|abd)/` with what follows it.
        b"(*napla:ab[^x]|abc)abc",
        // A body whose second choice the rest of the pattern needs.
        b"(?*(a|ab))\\1c",
        b"(*non_atomic_positive_lookahead:(a|ab)(b|))\\1\\2c",
        // `/\A(*napla:.*\b(\w++))(?>.*?\b\1\b){3}/` over a short subject
        // (the transcription leaves `\A` out too).
        b"(?*(?:a|b| )*?\\b(\\w++))(?>(?:a|b| )*?\\b\\1\\b){2}",
        // `/(*naplb:(.)..|(.)...)(\1|\2)/` with branches of one length.
        b"(*naplb:([^x])[^x]|([^x])a)(\\1|\\2)",
        b"(?<*(a|b)(a|b))(\\1|\\2)b",
        b"(*non_atomic_positive_lookbehind:(a|b)(a|b))a(?:\\2|\\1)",
    ];
    for pattern in patterns {
        let seen = agree(pattern, 0, b"ab c", 5);
        assert!(
            seen.napl_open > 0 && seen.napl_closed > 0 && seen.napl_back > 0,
            "{:?}: {seen:?}",
            String::from_utf8_lossy(pattern)
        );
    }
    // A lookbehind too near the subject's start backtracks.
    let seen = agree(b"(?<*(a|b)(a|b))(\\1|\\2)b", 0, b"ab", 4);
    assert!(seen.napl_short > 0, "{seen:?}");
    // Bodies of one instruction (#1838), which `spec_napl::look_n_at`
    // admits behind, and ahead when the item is not local: a class
    // behind, a backreference and a word boundary ahead.
    let one: [&[u8]; 4] = [
        b"(?<*[^x])[^x]c",
        b"(*naplb:a)(b|bc)c",
        b"([^x])(?*\\1)[^x]c",
        b"[^x](?*\\b)[^x]c",
    ];
    for pattern in one {
        let seen = agree(pattern, 0, b"ab c", 5);
        assert!(
            seen.napl_one > 0 && seen.napl_closed > 0 && seen.napl_back > 0,
            "{:?}: {seen:?}",
            String::from_utf8_lossy(pattern)
        );
    }
    // A one-instruction lookahead over a caseless set (VS-cset's local
    // item; `k` caseless in UTF mode is one) is refused, as
    // `spec_napl::look_n_at` refuses it.
    let co = CompileOptions::with_options(crate::options::UTF);
    let re = Regex::new(b"(?i)(?*k)k", &co).unwrap();
    let prog: &Program<u8> = re.program().vm().unwrap();
    let pc = prog
        .insts
        .iter()
        .position(|i| matches!(i, Inst::LookStart { .. }))
        .unwrap();
    assert!(
        matches!(prog.insts[pc + 1], Inst::CaselessSet(_)),
        "{:?}",
        prog.insts
    );
    assert!(look_n(prog, pc).is_none());
    // A non-atomic lookaround inside an atomic group (#1838): the group's
    // end meets the closed marker first and cuts below the group's mark
    // (`spec_napl::napl_step`'s `AtomicEnd` arm), the body's choices with
    // it: in the second, on "abac" the body's second choice would match
    // were they kept.
    for pattern in [
        b"(?>(?*(a|ab))[^x])\\1c".as_slice(),
        b"(?>(?*(ab|a))[^x])[^x]\\1c",
    ] {
        let seen = agree(pattern, 0, b"ab c", 5);
        assert!(
            seen.napl_atomic > 0 && seen.napl_closed > 0,
            "{:?}: {seen:?}",
            String::from_utf8_lossy(pattern)
        );
    }
}

#[test]
fn scan_substrings_answer_as_the_state_model() {
    // testinput2's scan_substring assertions (VS-scs, its lines 6673-6921),
    // in the forms `spec_scs::scs_prog` admits: no atomic, negative or
    // conditional lookaround beside them, no verb, no `(*ACCEPT)`, no
    // recursion. The transcription models no anchor, no `.` and only
    // possessive item repeats, so `$` is left out, `.` is a class and a
    // greedy item repeat possessive here. Each answers as the VM over
    // every subject: bodies entered over the scanned group, ended with the
    // outer view put back and their choices kept, and backtracked into
    // (the restore markers putting the scanned view back).
    let patterns: [&[u8]; 10] = [
        // `/([a-z]++)(*scs:(1)(stx)|(ne))(.)/`.
        b"([a-c]++)(*scs:(1)(ab)|(c))([^x])",
        // `/([a-z])([a-z]++)(#+)(*scs:(2)(ab.))/`.
        b"([a-c])([a-c]++)(#++)(*scs:(2)(ab[^x]))",
        // A body whose second choice the rest of the pattern needs.
        b"([a-c]++)(*scs:(1)(a|ab))\\2c",
        b"([a-c]++)#(*scs:(1)a|ab|abc|(abc))\\2",
        // Iterated (`/(a)(*scs:(1)b)+c/`).
        b"(a)(*scs:(1)a)+c",
        // A list of two groups (`/(?:(abc)|(?<PP>def)|ghi)(*scs:(1,'PP').(.))/`).
        b"(?:(ab)|(c#))(*scs:(1,2)[^x]([^x]))\\3",
        // Nested: the inner one scans another group from inside the outer
        // one's body.
        b"([ab])([ab])(*scs:(2)(*scs:(1)([ab]))([ab]))\\3\\4",
        // No group of the list set yet: the assertion fails
        // (`/(*scs:(1)a)(a)|x/`, `/(*scs:(1)a)?(a)/`).
        b"(*scs:(1)a)(a)|x",
        b"(*scs:(1)a)?(a)",
        // A backreference inside the body to a group past the scanned
        // view: its text is read from the whole subject (on `aa` the
        // view is `a` and group 2 is `[1,2)`; the match is `[0,2)`).
        b"(a)(a)(*scs:(1)\\2)",
    ];
    let mut all = Seen::default();
    for pattern in patterns {
        let seen = agree(pattern, 0, b"abc#x", 5);
        assert!(
            seen.scs_open > 0 || seen.scs_none > 0,
            "{:?}: {seen:?}",
            String::from_utf8_lossy(pattern)
        );
        all.scs_open += seen.scs_open;
        all.scs_none += seen.scs_none;
        all.scs_closed += seen.scs_closed;
        all.scs_restore += seen.scs_restore;
        all.napl_back += seen.napl_back;
    }
    assert!(
        all.scs_open > 0
            && all.scs_none > 0
            && all.scs_closed > 0
            && all.scs_restore > 0
            && all.napl_back > 0,
        "{all:?}"
    );
}

// The census VS-scs asks for: of testinput2's programs with a
// scan_substring, how many are of the forms `spec_scs::scs_prog` admits
// (every `LookStart` a `spec_scs::scs_at` one or a one-step one,
// `spec::look1_at` (#2047, #2108); no recursion, no verb but `spec::rv_verbs`'s
// (#2122), no `(*ACCEPT)`, the rest of `spec::specified_cv`'s kinds), and what keeps
// the rest out. `witness::wt_prog` is not transcribed: the admitted count
// is an upper bound.
#[test]
fn scs_census() {
    use crate::options::{CASELESS, DOTALL, DUPNAMES, EXTENDED, MULTILINE};
    use std::collections::BTreeMap;
    let (mut total, mut admitted) = (0, 0);
    let mut blocked: BTreeMap<String, usize> = BTreeMap::new();
    let tf = cg_pcre2_testdata::load(2).unwrap();
    'block: for block in &tf.blocks {
        let (Ok(pattern), Ok(mods)) = (&block.pattern, &block.modifiers) else {
            continue;
        };
        let mut options = 0;
        for m in mods {
            let bit = match m.name {
                "caseless" => CASELESS,
                "multiline" => MULTILINE,
                "dotall" => DOTALL,
                "extended" => EXTENDED,
                "dupnames" => DUPNAMES,
                "B" | "bincode" | "mark" | "g" | "global" => 0,
                _ => continue 'block,
            };
            if m.off {
                options &= !bit;
            } else {
                options |= bit;
            }
        }
        let Ok(re) = Regex::new(pattern, &CompileOptions::with_options(options)) else {
            continue;
        };
        let Some(vp) = re.program().vm() else {
            continue;
        };
        let p: &Program<u8> = vp;
        let scs: Vec<usize> = (0..p.insts.len())
            .filter(|&k| {
                matches!(
                    p.insts[k],
                    Inst::LookStart {
                        look: super::prog::Look {
                            kind: LookKind::ScanSubstring { .. },
                            ..
                        },
                        ..
                    }
                )
            })
            .collect();
        if scs.is_empty() {
            continue;
        }
        total += 1;
        let why = (0..p.insts.len()).find_map(|k| match p.insts[k] {
            Inst::LookStart { .. } if scs_ref(p, k).is_some() => None,
            // A one-step lookaround is admitted: a lookahead since #2047,
            // a lookbehind since #2108.
            Inst::LookStart { .. } if crate::linear::native::btenc::look1_x(p, k) => None,
            Inst::LookStart { look, .. } if matches!(look.kind, LookKind::ScanSubstring { .. }) => {
                Some("LookStart<scs, not scs_at>".to_string())
            }
            Inst::LookStart { .. } => Some("LookStart<other>".to_string()),
            // `spec::rv_verbs`, as `btscs::scs_prog_x` asks it (#2122): an
            // unnamed `(*COMMIT)`, `(*PRUNE)` or `(*SKIP)` that no negative
            // or condition lookaround encloses.
            Inst::Verb { .. }
                if {
                    let vk = crate::linear::native::btscope::verb_kind_x(p, k);
                    (vk == 1 || vk == 2 || vk == 3)
                        && crate::linear::native::btrecurse::rv_free_x(p, k)
                } =>
            {
                None
            }
            Inst::Verb { .. } => Some("Verb".to_string()),
            Inst::Recurse { .. } => Some("Recurse".to_string()),
            _ => cv_kinds_at(p, k),
        });
        match why {
            None => admitted += 1,
            Some(w) => *blocked.entry(w).or_default() += 1,
        }
    }
    println!(
        "scs_census: testinput2 {total} programs with a scan_substring, {admitted} of the admitted forms; blocked {blocked:?}"
    );
    // The record in verus/theorems/JIT-LOOK-scs.md: 45 of 69 at #2108's
    // one-step lookbehinds. A drop means the classifier no longer counts
    // a form `scs_prog` admits.
    assert!(total > 0 && admitted >= 45);
}

#[test]
fn newlines_answer_as_the_state_model() {
    // Lone `\R`s (two with a capture between them, so that they do not
    // become one repeat, which is #1783's second part), alternatives that
    // backtrack past one, the census's `(\R)*(.)` with a class for the dot
    // (the transcription leaves `.` and `^` out), and a possessive run
    // before one. It models only possessive repeats, so a greedy run's
    // give-back to a `\R` (#978's `.+\R`, `Machine::fails_at_once`'s `\R`
    // test) is proved but not run here.
    let patterns: [&[u8]; 6] = [
        b"\\R",
        b"\\R()\\R",
        b"(?:\\R()\\R|\\R)a",
        b"a(?:\\R|)()\\R",
        b"(\\R)*([^b])",
        b"a++\\R",
    ];
    // CR, LF, VT, NEL (one unit outside UTF mode) and a letter, under
    // either convention.
    for pattern in patterns {
        let seen = agree(pattern, 0, b"\r\n\x0b\x85a", 4);
        assert!(
            seen.nl_go > 0 && seen.nl_crlf > 0 && seen.nl_fail > 0,
            "{:?}: {seen:?}",
            String::from_utf8_lossy(pattern)
        );
        let any_crlf = [b"(*BSR_ANYCRLF)".as_slice(), pattern].concat();
        let seen = agree(&any_crlf, 0, b"\r\n\x0b\x85a", 4);
        assert!(
            seen.nl_go > 0 && seen.nl_crlf > 0 && seen.nl_fail > 0,
            "{:?}: {seen:?}",
            String::from_utf8_lossy(&any_crlf)
        );
    }
    // UTF mode: NEL and LS are characters of two and three units.
    for pattern in ["\\R", "(?:\\R()\\R|\\R)a", "a(?:\\R|)()\\R"] {
        let chars = ["\r", "\n", "\u{85}", "\u{2028}", "a"];
        let seen = agree_utf(pattern, false, 0, &chars, 3);
        assert!(
            seen.nl_go > 0 && seen.nl_crlf > 0 && seen.nl_fail > 0,
            "{pattern:?}: {seen:?}"
        );
    }
}

#[test]
fn callouts_answer_as_the_state_model() {
    // Callout points (VS-callout, #1831), run with no callout function:
    // numbered and string ones, the census's alternatives that backtrack
    // past one, one in a lookahead, and automatic callouts at every item.
    // Each pattern also has a backreference or a condition, so it is not
    // one the state model's older runs take.
    let patterns: [&[u8]; 4] = [
        b"(a)(?C1)\\1",
        b"(?:(a)(?C1)bb|aa(?C2)b)",
        b"(a)?(?C\"x\")(?(1)b|c)",
        b"(?=(a)(?C3))\\1b",
    ];
    for pattern in patterns {
        let seen = agree(pattern, 0, b"abc", 4);
        assert!(
            seen.co_go > 0,
            "{:?}: {seen:?}",
            String::from_utf8_lossy(pattern)
        );
    }
    let seen = agree(b"(a|b)\\1", crate::options::AUTO_CALLOUT, b"ab", 4);
    assert!(seen.co_go > 0, "auto: {seen:?}");
}

// The census VS-R asks for (#1783): of the programs of testinput1, 2, 4
// and 5 with a `\R`, each pattern's mode taken from its own modifiers,
// how many have one only outside a repeat and how many in a `RepeatOne`
// (#1783's second part), how many are memo-planned, how many are of
// `spec::specified_cv`'s kinds with a lone `\R` admitted, and what keeps
// the rest out.
#[test]
fn nl_census() {
    use crate::options::{CASELESS, DOTALL, EXTENDED, MULTILINE, UCP, UTF};
    use std::collections::BTreeMap;
    // (file, utf) -> (programs, with a repeated `\R`, memo-planned, of the
    // kinds with `\R` admitted).
    let mut rows: BTreeMap<(u32, bool), (usize, usize, usize, usize)> = BTreeMap::new();
    let mut blocked: BTreeMap<String, usize> = BTreeMap::new();
    let mut rec = 0;
    for file in [1, 2, 4, 5] {
        let tf = cg_pcre2_testdata::load(file).unwrap();
        'block: for block in &tf.blocks {
            let (Ok(pattern), Ok(mods)) = (&block.pattern, &block.modifiers) else {
                continue;
            };
            let mut options = 0;
            for m in mods {
                let bit = match m.name {
                    "caseless" => CASELESS,
                    "multiline" => MULTILINE,
                    "dotall" => DOTALL,
                    "extended" => EXTENDED,
                    "utf" => UTF,
                    "ucp" => UCP,
                    _ => continue 'block,
                };
                if m.off {
                    options &= !bit;
                } else {
                    options |= bit;
                }
            }
            let Ok(re) = Regex::new(pattern, &CompileOptions::with_options(options)) else {
                continue;
            };
            let Some(vp) = re.program().vm() else {
                continue;
            };
            let p: &Program<u8> = vp;
            if !p.insts.iter().any(|i| matches!(i, Inst::AnyNewline)) {
                continue;
            }
            let row = rows.entry((file, p.utf)).or_default();
            row.0 += 1;
            let repeated = (0..p.insts.len()).any(|k| {
                matches!(p.insts[k], Inst::RepeatOne { .. })
                    && matches!(p.insts.get(k + 1), Some(Inst::AnyNewline))
            });
            if repeated {
                row.1 += 1;
            }
            let memo = vp.memo_plan().points() != 0;
            if memo {
                row.2 += 1;
            }
            let rest = (0..p.insts.len()).find_map(|k| {
                if matches!(p.insts[k], Inst::RepeatOne { .. })
                    && matches!(p.insts.get(k + 1), Some(Inst::AnyNewline))
                {
                    Some("RepeatOne<AnyNewline>".to_string())
                } else if matches!(p.insts[k], Inst::AnyNewline) {
                    None
                } else {
                    cv_kinds_at(p, k)
                }
            });
            match rest {
                None if !memo => {
                    row.3 += 1;
                    // `spec::nl_inst` admits a lone `\R` only in a program
                    // with no recursion.
                    if p.insts
                        .iter()
                        .any(|i| matches!(i, Inst::Recurse { .. } | Inst::GroupEnd { .. }))
                    {
                        rec += 1;
                    }
                }
                None => *blocked.entry("memo".to_string()).or_default() += 1,
                Some(f) => *blocked.entry(f).or_default() += 1,
            }
        }
    }
    let kept: usize = rows.values().map(|r| r.3).sum();
    eprintln!(
        "\\R programs per (file, utf): (total, repeated, memo-planned, of specified_cv's kinds with \\R) {rows:?}; with recursion {rec}, so admitted {}; blocked {blocked:?}",
        kept - rec
    );
    assert!(kept > 0);
    assert!(rec < kept);
}

// The census VS-X asks for (#1668): of the programs of testinput1, 2,
// 4 and 5 with a `\X`, each pattern's mode taken from its own modifiers,
// how many have one only outside a repeat and how many in a
// `RepeatOne` (left for after #1356), how many are memo-planned, how many
// are of `spec::specified_cv`'s kinds with a `\X` of its own admitted,
// and what keeps the rest out; per file and mode.
#[test]
fn xg_census() {
    use crate::options::{CASELESS, DOTALL, EXTENDED, MULTILINE, UCP, UTF};
    use std::collections::BTreeMap;
    // (file, utf) -> (programs, with a repeated `\X`, memo-planned, of the
    // kinds with `\X` admitted).
    let mut rows: BTreeMap<(u32, bool), (usize, usize, usize, usize)> = BTreeMap::new();
    let mut blocked: BTreeMap<String, usize> = BTreeMap::new();
    let mut rec = 0;
    for file in [1, 2, 4, 5] {
        let tf = cg_pcre2_testdata::load(file).unwrap();
        'block: for block in &tf.blocks {
            let (Ok(pattern), Ok(mods)) = (&block.pattern, &block.modifiers) else {
                continue;
            };
            let mut options = 0;
            for m in mods {
                let bit = match m.name {
                    "caseless" => CASELESS,
                    "multiline" => MULTILINE,
                    "dotall" => DOTALL,
                    "extended" => EXTENDED,
                    "utf" => UTF,
                    "ucp" => UCP,
                    _ => continue 'block,
                };
                if m.off {
                    options &= !bit;
                } else {
                    options |= bit;
                }
            }
            let Ok(re) = Regex::new(pattern, &CompileOptions::with_options(options)) else {
                continue;
            };
            let Some(vp) = re.program().vm() else {
                continue;
            };
            let p: &Program<u8> = vp;
            if !p.insts.iter().any(|i| matches!(i, Inst::ExtGrapheme)) {
                continue;
            }
            let row = rows.entry((file, p.utf)).or_default();
            row.0 += 1;
            let repeated = (0..p.insts.len()).any(|k| {
                matches!(p.insts[k], Inst::RepeatOne { .. })
                    && matches!(p.insts.get(k + 1), Some(Inst::ExtGrapheme))
            });
            if repeated {
                row.1 += 1;
            }
            let memo = vp.memo_plan().points() != 0;
            if memo {
                row.2 += 1;
            }
            let rest = (0..p.insts.len()).find_map(|k| {
                if matches!(p.insts[k], Inst::ExtGrapheme) {
                    None
                } else if matches!(p.insts[k], Inst::RepeatOne { .. })
                    && matches!(p.insts.get(k + 1), Some(Inst::ExtGrapheme))
                {
                    Some("RepeatOne<ExtGrapheme>".to_string())
                } else {
                    cv_kinds_at(p, k)
                }
            });
            match rest {
                None if !memo => {
                    row.3 += 1;
                    // VS-X-b: `spec::xg_inst` admits a lone `\X` only in a
                    // program with no recursion.
                    if p.insts
                        .iter()
                        .any(|i| matches!(i, Inst::Recurse { .. } | Inst::GroupEnd { .. }))
                    {
                        rec += 1;
                    }
                }
                None => *blocked.entry("memo".to_string()).or_default() += 1,
                Some(f) => *blocked.entry(f).or_default() += 1,
            }
        }
    }
    let kept: usize = rows.values().map(|r| r.3).sum();
    eprintln!(
        "\\X programs per (file, utf): (total, repeated, memo-planned, of specified_cv's kinds with \\X) {rows:?}; with recursion {rec}, so admitted {}; blocked {blocked:?}",
        kept - rec
    );
    assert!(kept > 0);
    assert!(rec < kept);
}

// VS-prop (#1791): a lone `\p{..}` or `\P{..}` and its possessive repeat
// as the state model's local items (`spec::char_ok`'s arm,
// `verify::prop_spec`), against the VM, in UTF mode and not. Two items
// with a capture between them, so that they do not become one repeat,
// and alternatives that backtrack past one.
#[test]
fn props_answer_as_the_state_model() {
    let patterns = [
        "\\pL",
        "\\P{L}",
        "\\pL()\\p{Nd}",
        "(?:\\pL()\\P{Nd}|\\pN)a",
        "\\p{Greek}*+\\P{L}",
        "\\pN{2,}+()",
        "\\p{Lu}?+()\\P{Lu}",
    ];
    // UTF mode: ASCII letters and a digit, Greek letters (one capital),
    // an Arabic-Indic digit, a combining grave accent and a hyphen.
    let chars = [
        "a", "A", "1", "\u{3b1}", "\u{391}", "\u{663}", "\u{300}", "-",
    ];
    // Each pattern takes a character with a property; a lone one is also
    // refused somewhere, and a repeat takes some.
    let check = |pattern: &str, seen: &Seen| {
        assert!(seen.prop_go + seen.prop_rep > 0, "{pattern:?}: {seen:?}");
        if pattern.contains("+()") || pattern.contains("*+") {
            assert!(seen.prop_rep > 0, "{pattern:?}: {seen:?}");
        } else {
            assert!(seen.prop_fail > 0, "{pattern:?}: {seen:?}");
        }
    };
    for pattern in patterns {
        check(pattern, &agree_utf(pattern, false, 0, &chars, 4));
    }
    // Outside UTF mode each unit is a character: letters, a digit, the
    // Latin-1 feminine ordinal (Lo), superscript two (No), a hyphen and a
    // high unit (no Greek: that repeat takes none).
    for pattern in patterns {
        let seen = agree(pattern.as_bytes(), 0, b"aA1\xaa\xb2-\xff", 4);
        if !pattern.contains("Greek") {
            check(pattern, &seen);
        }
    }
}

// The census VS-prop asks for (#1791): of the programs of testinput1, 2,
// 4 and 5 with a `\p{..}` or `\P{..}`, each pattern's mode taken from its
// own modifiers, how many have one in a `RepeatOne`, how many are
// memo-planned, how many are of `spec::specified_cv`'s kinds (a property
// that converts being a local item, `spec_prop::prop_local`) and so
// admitted, and what keeps the rest out; per file and mode.
#[test]
fn prop_census() {
    use crate::options::{CASELESS, DOTALL, EXTENDED, MULTILINE, UCP, UTF};
    use std::collections::BTreeMap;
    // (file, utf) -> (programs, with a repeated property, memo-planned,
    // admitted).
    let mut rows: BTreeMap<(u32, bool), (usize, usize, usize, usize)> = BTreeMap::new();
    let mut blocked: BTreeMap<String, usize> = BTreeMap::new();
    for file in [1, 2, 4, 5] {
        let tf = cg_pcre2_testdata::load(file).unwrap();
        'block: for block in &tf.blocks {
            let (Ok(pattern), Ok(mods)) = (&block.pattern, &block.modifiers) else {
                continue;
            };
            let mut options = 0;
            for m in mods {
                let bit = match m.name {
                    "caseless" => CASELESS,
                    "multiline" => MULTILINE,
                    "dotall" => DOTALL,
                    "extended" => EXTENDED,
                    "utf" => UTF,
                    "ucp" => UCP,
                    _ => continue 'block,
                };
                if m.off {
                    options &= !bit;
                } else {
                    options |= bit;
                }
            }
            let Ok(re) = Regex::new(pattern, &CompileOptions::with_options(options)) else {
                continue;
            };
            let Some(vp) = re.program().vm() else {
                continue;
            };
            let p: &Program<u8> = vp;
            if !p.insts.iter().any(|i| matches!(i, Inst::Prop { .. })) {
                continue;
            }
            // Every property the compiler emits converts.
            assert!(
                p.insts.iter().all(|i| match i {
                    Inst::Prop { prop, .. } => super::unicode::operand_known(*prop),
                    _ => true,
                }),
                "{pattern:?}"
            );
            let row = rows.entry((file, p.utf)).or_default();
            row.0 += 1;
            let repeated = (0..p.insts.len()).any(|k| {
                matches!(p.insts[k], Inst::RepeatOne { .. })
                    && matches!(p.insts.get(k + 1), Some(Inst::Prop { .. }))
            });
            if repeated {
                row.1 += 1;
            }
            let memo = vp.memo_plan().points() != 0;
            if memo {
                row.2 += 1;
            }
            let rest = (0..p.insts.len()).find_map(|k| {
                if matches!(p.insts[k], Inst::ExtGrapheme | Inst::AnyNewline) {
                    // `spec::xg_inst` and `spec::nl_inst`, with no recursion.
                    None
                } else {
                    cv_kinds_at(p, k)
                }
            });
            match rest {
                None if !memo => row.3 += 1,
                None => *blocked.entry("memo".to_string()).or_default() += 1,
                Some(f) => *blocked.entry(f).or_default() += 1,
            }
        }
    }
    let admitted: usize = rows.values().map(|r| r.3).sum();
    eprintln!(
        "\\p programs per (file, utf): (total, repeated, memo-planned, admitted) {rows:?}; admitted {admitted}; blocked {blocked:?}"
    );
    // The figures verus/theorems/VS4r-prop.md and docs/jit.md's VS-prop
    // row cite: a change that moves them updates those docs too.
    let total: usize = rows.values().map(|r| r.0).sum();
    let memo: usize = rows.values().map(|r| r.2).sum();
    // VS-lbu-c (VS4s-lbu-c.md): 2 more, `(?<=A\p{Nd})XYZ` and `(?<!\pL)XYZ`
    // in UTF mode, whose lookbehind is now a group the state model runs.
    assert_eq!((total, admitted, memo), (186, 168, 15));
}

// VS-cset (#1825): a lone caseless set and its possessive repeat as the
// state model's local items (`spec::char_ok`'s arm,
// `spec_cset::cset_char`), against the VM, in UTF mode. `k` and `s` have
// a third case each (KELVIN SIGN, LATIN SMALL LETTER LONG S), so caseless
// they compile to `CaselessSet`. Two items with a capture between them,
// so that they do not become one literal or repeat, and alternatives
// that backtrack past one.
#[test]
fn csets_answer_as_the_state_model() {
    let patterns = [
        "(?i)k",
        "(?i)s()k",
        "(?i)(?:k()s|s)b",
        "(?i)k*+()x",
        "(?i)s{2,}+()",
        "(?i)k?+()s",
    ];
    // The members of both sets, a letter in neither and a two-unit one.
    let chars = [
        "k", "K", "\u{212a}", "s", "S", "\u{17f}", "b", "x", "\u{e9}",
    ];
    for pattern in patterns {
        let seen = agree_utf(pattern, false, 0, &chars, 4);
        assert!(seen.cset_go + seen.cset_rep > 0, "{pattern:?}: {seen:?}");
        if pattern.contains("+()") {
            assert!(seen.cset_rep > 0, "{pattern:?}: {seen:?}");
        } else {
            assert!(seen.cset_fail > 0, "{pattern:?}: {seen:?}");
        }
    }
}

// The census VS-cset asks for (#1825): of the programs of testinput1,
// 2, 4 and 5 with a `CaselessSet`, each pattern's mode taken from its own
// modifiers, how many have one in a `RepeatOne`, how many are
// memo-planned, how many are of `spec::specified_cv`'s kinds (a caseless
// set being a local item) and so admitted, and what keeps the rest out;
// per file and mode.
#[test]
fn cset_census() {
    use crate::options::{CASELESS, DOTALL, EXTENDED, MULTILINE, UCP, UTF};
    use std::collections::BTreeMap;
    // (file, utf) -> (programs, with a repeated set, memo-planned,
    // admitted).
    let mut rows: BTreeMap<(u32, bool), (usize, usize, usize, usize)> = BTreeMap::new();
    let mut blocked: BTreeMap<String, usize> = BTreeMap::new();
    for file in [1, 2, 4, 5] {
        let tf = cg_pcre2_testdata::load(file).unwrap();
        'block: for block in &tf.blocks {
            let (Ok(pattern), Ok(mods)) = (&block.pattern, &block.modifiers) else {
                continue;
            };
            let mut options = 0;
            for m in mods {
                let bit = match m.name {
                    "caseless" => CASELESS,
                    "multiline" => MULTILINE,
                    "dotall" => DOTALL,
                    "extended" => EXTENDED,
                    "utf" => UTF,
                    "ucp" => UCP,
                    _ => continue 'block,
                };
                if m.off {
                    options &= !bit;
                } else {
                    options |= bit;
                }
            }
            let Ok(re) = Regex::new(pattern, &CompileOptions::with_options(options)) else {
                continue;
            };
            let Some(vp) = re.program().vm() else {
                continue;
            };
            let p: &Program<u8> = vp;
            if !p.insts.iter().any(|i| matches!(i, Inst::CaselessSet(_))) {
                continue;
            }
            // Every set the compiler emits exists.
            assert!(
                p.insts.iter().all(|i| match i {
                    Inst::CaselessSet(k) => (*k as usize) < p.sets.len(),
                    _ => true,
                }),
                "{pattern:?}"
            );
            let row = rows.entry((file, p.utf)).or_default();
            row.0 += 1;
            let repeated = (0..p.insts.len()).any(|k| {
                matches!(p.insts[k], Inst::RepeatOne { .. })
                    && matches!(p.insts.get(k + 1), Some(Inst::CaselessSet(_)))
            });
            if repeated {
                row.1 += 1;
            }
            let memo = vp.memo_plan().points() != 0;
            if memo {
                row.2 += 1;
            }
            let rest = (0..p.insts.len()).find_map(|k| {
                if matches!(p.insts[k], Inst::ExtGrapheme | Inst::AnyNewline) {
                    // `spec::xg_inst` and `spec::nl_inst`, with no recursion.
                    None
                } else {
                    cv_kinds_at(p, k)
                }
            });
            match rest {
                None if !memo => row.3 += 1,
                None => *blocked.entry("memo".to_string()).or_default() += 1,
                Some(f) => *blocked.entry(f).or_default() += 1,
            }
        }
    }
    let admitted: usize = rows.values().map(|r| r.3).sum();
    eprintln!(
        "caseless set programs per (file, utf): (total, repeated, memo-planned, admitted) {rows:?}; admitted {admitted}; blocked {blocked:?}"
    );
    // The figures verus/theorems/JIT-UTF-cset.md cites: a change that
    // moves them updates that doc too.
    let total: usize = rows.values().map(|r| r.0).sum();
    let memo: usize = rows.values().map(|r| r.2).sum();
    assert_eq!((total, admitted, memo), (71, 71, 0));
}

// The census VS-look-cond asks for: of the programs of testinput1, 2, 4
// and 5 with an assertion condition (a `LookStart` with `cond_no` set),
// how many have only conditions `spec::look_c_at` takes, and how many
// are of `spec::specified_cv`'s kinds with them admitted, and what keeps
// the rest out. Each of those is one `specified_cv` admits
// (`spec::look_c_inst`, #1530's second slice): no recursion (the kinds
// leave it out) and every condition's "no" branch past its `LookStart`.
#[test]
fn look_cond_census() {
    use crate::options::{CASELESS, DOTALL, EXTENDED, MULTILINE, UCP, UTF};
    use std::collections::BTreeMap;
    let (mut total, mut taken, mut kept, mut memo, mut admitted) = (0, 0, 0, 0, 0);
    let mut per_file: BTreeMap<u32, (usize, usize, usize)> = BTreeMap::new();
    let mut blocked: BTreeMap<String, usize> = BTreeMap::new();
    for file in [1, 2, 4, 5] {
        let tf = cg_pcre2_testdata::load(file).unwrap();
        'block: for block in &tf.blocks {
            let (Ok(pattern), Ok(mods)) = (&block.pattern, &block.modifiers) else {
                continue;
            };
            let mut options = 0;
            for m in mods {
                let bit = match m.name {
                    "caseless" => CASELESS,
                    "multiline" => MULTILINE,
                    "dotall" => DOTALL,
                    "extended" => EXTENDED,
                    "utf" => UTF,
                    "ucp" => UCP,
                    _ => continue 'block,
                };
                if m.off {
                    options &= !bit;
                } else {
                    options |= bit;
                }
            }
            let Ok(re) = Regex::new(pattern, &CompileOptions::with_options(options)) else {
                continue;
            };
            let Some(vp) = re.program().vm() else {
                continue;
            };
            let p: &Program<u8> = vp;
            let conds: Vec<usize> = (0..p.insts.len())
                .filter(|&k| {
                    matches!(
                        p.insts[k],
                        Inst::LookStart {
                            cond_no: Some(_),
                            ..
                        }
                    )
                })
                .collect();
            if conds.is_empty() {
                continue;
            }
            total += 1;
            let e = per_file.entry(file).or_default();
            e.0 += 1;
            if !conds.iter().all(|&k| look_c(p, k).is_some()) {
                *blocked.entry("LookStart<cond>".to_string()).or_default() += 1;
                continue;
            }
            taken += 1;
            e.1 += 1;
            // With the conditions admitted, the rest of the program must
            // be of `specified_cv`'s kinds.
            let rest = (0..p.insts.len()).find_map(|k| {
                if conds.contains(&k) {
                    None
                } else {
                    cv_kinds_at(p, k)
                }
            });
            match rest {
                None => {
                    kept += 1;
                    e.2 += 1;
                    if vp.memo_plan().points() != 0 {
                        memo += 1;
                    }
                    let recursion = p
                        .insts
                        .iter()
                        .any(|i| matches!(i, Inst::Recurse { .. } | Inst::GroupEnd { .. }));
                    if !recursion
                        && conds
                            .iter()
                            .all(|&k| look_c(p, k).is_some_and(|(_, _, _, no)| no > k))
                    {
                        admitted += 1;
                    }
                }
                Some(f) => *blocked.entry(f).or_default() += 1,
            }
        }
    }
    eprintln!(
        "assertion-condition programs {total}, conditions all look_c_at {taken}, of specified_cv's kinds with them {kept} (memo-planned {memo}, admitted by look_c_inst {admitted}); per file (total, look_c_at, kinds) {per_file:?}; blocked {blocked:?}"
    );
    assert!(kept > 0 && memo <= kept && kept <= taken && taken <= total);
    assert_eq!(admitted, kept);
}

// VS-cond-R (#1793): the recursion conditions answer as the state
// model's mirror does (`spec::cond_next_r` over `spec::rec_open`), each
// both holding and not: `(?(R)` at the top and inside a call, `(?(Rn)` in
// group n called and not, inside a call of another group, and
// `(?(R&name)` over a duplicated name's list.
#[test]
fn recursion_conditions_answer_as_the_state_model() {
    use crate::options::{DUPNAMES, EXTENDED};
    for (pattern, options, alphabet, max, kind) in [
        // testinput1's `(?(R)a+|(?R)b)` and `((?(R)a+|(?1)b))`, with
        // possessive repeats, which the mirror models.
        (&b"(?(R)a++|(?R)b)"[..], 0, &b"ab"[..], 4, 0),
        (b"((?(R)a++|(?1)b))", 0, b"ab", 4, 0),
        (b"(a(?(R1)b|c))(?1)", 0, b"abc", 4, 1),
        (b"(a(?(R1)b|c))(x(?1)y)?", 0, b"abcxy", 5, 1),
        // Inside a call of the group around it.
        (b"(x(a(?(R1)b|c))y)?(?1)", 0, b"abcxy", 5, 1),
        (b"(?<A> a (?(R&A)b|c)) (?1)", EXTENDED, b"abc", 4, 1),
        (b"(?<A>a(?(R&A)b|c))(?<A>x)?(?1)", DUPNAMES, b"abcx", 4, 2),
    ] {
        let re = Regex::new(pattern, &CompileOptions::with_options(options)).unwrap();
        let p: &Program<u8> = re.program().vm().unwrap();
        let has = |want: u8| {
            p.insts.iter().any(|i| match i {
                Inst::Cond { cond, .. } => match cond {
                    Condition::Recursion => want == 0,
                    Condition::RecursionGroup(_) => want == 1,
                    Condition::RecursionList(_) => want == 2,
                    _ => false,
                },
                _ => false,
            })
        };
        let what = |seen: &Seen| format!("{:?}: {seen:?}", String::from_utf8_lossy(pattern));
        assert!(has(kind), "{}", String::from_utf8_lossy(pattern));
        assert!(
            chain_map(p).is_some(),
            "{}",
            String::from_utf8_lossy(pattern)
        );
        let seen = agree(pattern, options, alphabet, max);
        assert!(seen.cond_r_yes > 0 && seen.cond_r_no > 0, "{}", what(&seen));
    }
}

// The census VS-cond asks for: of the programs of testinput1, 2, 4 and 5
// with a conditional group (`Inst::Cond`), how many have only conditions
// on the capture state (`spec::cond_inst`), how many are of
// `spec::specified_cv`'s kinds, and what keeps the rest out.
#[test]
fn cond_census() {
    use crate::options::{CASELESS, DOTALL, DUPNAMES, EXTENDED, MULTILINE, UCP, UTF};
    use std::collections::BTreeMap;
    let (mut total, mut capture, mut kept, mut memo) = (0, 0, 0, 0);
    let (mut cond_r, mut cond_r_admitted) = (0, 0);
    let mut cond_r_list: Vec<String> = Vec::new();
    let mut cond_r_blocked: BTreeMap<String, usize> = BTreeMap::new();
    let mut per_file: BTreeMap<u32, (usize, usize)> = BTreeMap::new();
    let mut refused: BTreeMap<String, usize> = BTreeMap::new();
    for file in [1, 2, 4, 5] {
        let tf = cg_pcre2_testdata::load(file).unwrap();
        'block: for block in &tf.blocks {
            let (Ok(pattern), Ok(mods)) = (&block.pattern, &block.modifiers) else {
                continue;
            };
            let mut options = 0;
            for m in mods {
                let bit = match m.name {
                    "caseless" => CASELESS,
                    "multiline" => MULTILINE,
                    "dotall" => DOTALL,
                    "extended" => EXTENDED,
                    "dupnames" => DUPNAMES,
                    "utf" => UTF,
                    "ucp" => UCP,
                    _ => continue 'block,
                };
                if m.off {
                    options &= !bit;
                } else {
                    options |= bit;
                }
            }
            let Ok(re) = Regex::new_tiered_up(pattern, &CompileOptions::with_options(options))
            else {
                continue;
            };
            let Some(vm) = re.program().vm() else {
                continue;
            };
            let p: &Program<u8> = vm;
            if !p.insts.iter().any(|i| matches!(i, Inst::Cond { .. })) {
                continue;
            }
            total += 1;
            let e = per_file.entry(file).or_default();
            e.0 += 1;
            if capture_only(p) {
                capture += 1;
            }
            match cv_kinds(p) {
                None => {
                    kept += 1;
                    e.1 += 1;
                    // As in `count_census`: a plan with points runs
                    // where no `specified_cv` clause speaks.
                    if vm.memo_plan().points() != 0 {
                        memo += 1;
                    }
                }
                Some(kind) => *refused.entry(kind).or_default() += 1,
            }
            // VS-cond-R (#1793): a program with a recursion condition is
            // of `specified_cv`'s kinds when its other instructions are,
            // with its recursion's instructions admitted under a chain
            // map (`spec::cond_r_ok`, `spec::rec_ready`).
            let is_rec = |i: &Inst| match i {
                Inst::Recurse { .. } | Inst::GroupEnd { .. } => true,
                Inst::Cond { cond, .. } => matches!(
                    cond,
                    Condition::Recursion
                        | Condition::RecursionGroup(_)
                        | Condition::RecursionList(_)
                ),
                _ => false,
            };
            if capture_only(p) {
                continue;
            }
            cond_r += 1;
            let rest = (0..p.insts.len()).find_map(|k| {
                if is_rec(&p.insts[k]) {
                    None
                } else {
                    cv_kinds_at(p, k)
                }
            });
            match rest {
                None if chain_map(p).is_some() => {
                    cond_r_admitted += 1;
                    cond_r_list.push(String::from_utf8_lossy(pattern).into_owned());
                }
                None => *cond_r_blocked.entry("unchained".to_string()).or_default() += 1,
                Some(kind) => *cond_r_blocked.entry(kind).or_default() += 1,
            }
        }
    }
    eprintln!(
        "cond census: {total} programs with a conditional group, {capture} with only conditions on \
         the capture state, {kept} of specified_cv's kinds, {memo} of those with a memo plan \
         (per file, programs and kept: {per_file:?}); refused: {refused:?}"
    );
    eprintln!(
        "cond census (VS-cond-R): {cond_r} programs with a recursion condition, {cond_r_admitted} \
         of specified_cv's kinds with it: {cond_r_list:?}; blocked: {cond_r_blocked:?}"
    );
    assert!(kept > 0 && memo <= kept && kept <= capture && capture <= total);
    assert!(cond_r_admitted > 0 && cond_r_admitted <= cond_r && cond_r + capture == total);
}

/// Every condition of `p` reads only the capture state (`spec::cond_inst`).
fn capture_only(p: &Program<u8>) -> bool {
    p.insts.iter().all(|i| match i {
        Inst::Cond { cond, .. } => matches!(cond, Condition::Group(_) | Condition::GroupList(_)),
        _ => true,
    })
}

#[test]
fn counted_groups_answer_as_the_state_model() {
    // A counted group (VS-count): `Repeat` below its minimum, at its
    // maximum and between, greedy and lazy, bounded and not.
    for pattern in [
        &b"(?:ab){2,3}"[..],
        b"(?:ab){2,3}?b",
        b"(?:a|b){2,}c",
        b"(?:a|b){2,}?c",
        b"(a|b){1,2}\\1",
        b"(a|)\\1{2,3}b",
        b"(?:a(b)?){2}",
    ] {
        let seen = agree(pattern, 0, b"abc", 7);
        assert!(
            seen.count_low > 0
                && (seen.count_greedy > 0 || seen.count_lazy > 0 || seen.count_max > 0),
            "{:?}: {seen:?}",
            String::from_utf8_lossy(pattern)
        );
    }
    let seen = agree(b"(?:ab){2,3}", 0, b"ab", 8);
    assert!(seen.count_max > 0 && seen.count_greedy > 0, "{seen:?}");
    let seen = agree(b"(?:ab){2,3}?b", 0, b"ab", 8);
    assert!(seen.count_lazy > 0, "{seen:?}");
    // A group repeat that can match empty (`NullCheck`): an iteration
    // that matched nothing leaves the loop.
    for pattern in [
        &b"(a|)*b"[..],
        b"(a|)+b",
        b"(a|)*?b",
        b"(a|)\\1*b",
        b"(?:a|())*\\1b",
        b"(a|){2,}b",
    ] {
        let seen = agree(pattern, 0, b"ab", 6);
        assert!(
            seen.null_exit > 0 && seen.null_on > 0,
            "{:?}: {seen:?}",
            String::from_utf8_lossy(pattern)
        );
    }
}

// The census VS-count asks for: of the VM programs of testinput1, 2, 4
// and 5 (the ones the linear engine does not take) with a counted group's
// test (`Inst::Repeat`) or an empty-iteration check (`Inst::NullCheck`),
// how many are of `spec::specified_cv`'s kinds, and what keeps the rest
// out.
#[test]
fn count_census() {
    use crate::options::{CASELESS, DOTALL, DUPNAMES, EXTENDED, MULTILINE, UCP, UTF};
    use std::collections::BTreeMap;
    let (mut total, mut kept, mut memo) = (0, 0, 0);
    let mut per_file: BTreeMap<u32, (usize, usize)> = BTreeMap::new();
    let mut refused: BTreeMap<String, usize> = BTreeMap::new();
    for file in [1, 2, 4, 5] {
        let tf = cg_pcre2_testdata::load(file).unwrap();
        'block: for block in &tf.blocks {
            let (Ok(pattern), Ok(mods)) = (&block.pattern, &block.modifiers) else {
                continue;
            };
            let mut options = 0;
            for m in mods {
                let bit = match m.name {
                    "caseless" => CASELESS,
                    "multiline" => MULTILINE,
                    "dotall" => DOTALL,
                    "extended" => EXTENDED,
                    "dupnames" => DUPNAMES,
                    "utf" => UTF,
                    "ucp" => UCP,
                    _ => continue 'block,
                };
                if m.off {
                    options &= !bit;
                } else {
                    options |= bit;
                }
            }
            let Ok(re) = Regex::new_tiered_up(pattern, &CompileOptions::with_options(options))
            else {
                continue;
            };
            if re.program().linear().is_some() {
                continue;
            }
            let Some(vm) = re.program().vm() else {
                continue;
            };
            let p: &Program<u8> = vm;
            if !p
                .insts
                .iter()
                .any(|i| matches!(i, Inst::Repeat { .. } | Inst::NullCheck { .. }))
            {
                continue;
            }
            total += 1;
            let e = per_file.entry(file).or_default();
            e.0 += 1;
            match cv_kinds(p) {
                None => {
                    kept += 1;
                    e.1 += 1;
                    // A plan with points runs through `exec_memo`
                    // (`run_attempt::<true>`), where no `specified_cv`
                    // clause speaks.
                    if vm.memo_plan().points() != 0 {
                        memo += 1;
                    }
                }
                Some(kind) => *refused.entry(kind).or_default() += 1,
            }
        }
    }
    eprintln!(
        "count census: {total} programs with a counted group's test or an empty-iteration check, \
         {kept} of specified_cv's kinds, {memo} of those with a memo plan (per file, programs \
         and kept: {per_file:?}); refused: {refused:?}"
    );
    assert!(kept > 0 && memo <= kept && kept <= total);
}

#[test]
fn recursion_answers_as_the_state_model() {
    // Whole-pattern and group recursion (VS-recurse): calls, returns that
    // restore the caller's captures, a return list that keeps some, a
    // called group's end passed over outside its recursion, and
    // backtracking back into a recursion after it returned.
    for pattern in [
        &b"a(?R)?b"[..],
        b"(a|b(?1))c",
        b"(a(?1)?b)c",
        b"(?1)(a|b)",
        b"(a)(?1)(?1)",
        b"(a|ab)(?1)c",
        b"(a|)(?1)b",
        b"((a)|b)(?1)",
        b"(?:(a)|b)(?1)\\1?",
        b"(a(b)?)(?1(2))c",
        b"(a(b)?)(?1(1,2))",
        b"(?<x>a|b(?&x))(?&x)",
    ] {
        let seen = agree(pattern, 0, b"abc", 6);
        assert!(
            seen.rec_call > 0 && seen.rec_ret > 0,
            "{:?}: {seen:?}",
            String::from_utf8_lossy(pattern)
        );
    }
    let seen = agree(b"(a|ab)(?1)c", 0, b"abc", 6);
    assert!(seen.rec_back > 0, "{seen:?}");
    let seen = agree(b"(?1)(a|b)", 0, b"ab", 6);
    assert!(seen.rec_pass > 0, "{seen:?}");
    let seen = agree(b"(a(b)?)(?1(2))c", 0, b"abc", 6);
    assert!(seen.rec_kept > 0, "{seen:?}");
}

#[test]
fn recursion_registers_answer_as_the_state_model() {
    // A callee that changes a register its caller reads after the return
    // (VS-recurse-b): a counted loop and a possibly-empty loop inside the
    // called group with a call inside them, so the recursion runs the
    // same loop on the same register; a call inside a counted loop; and a
    // mutual recursion, two open calls whose returns pair through
    // `spec::rec_open`. Each row has a return whose caller's registers
    // differ from the callee's; a transcription that keeps the callee's
    // registers on return (`regs: c.regs`) fails it.
    for (pattern, alphabet, max) in [
        (&b"((?:a(?1)?){2}b)"[..], &b"ab"[..], 8),
        (b"((?:a|c(?1))*b)", b"abc", 6),
        (b"(?:(?1)x){2}((?:ab){1,2})", b"abx", 8),
        (b"(a(?2)?c)(b(?1)?d)", b"abcd", 6),
    ] {
        let seen = agree(pattern, 0, alphabet, max);
        assert!(
            seen.rec_call > 0 && seen.rec_ret > 0 && seen.rec_regs > 0,
            "{:?}: {seen:?}",
            String::from_utf8_lossy(pattern)
        );
    }
}

#[test]
fn verbs_in_recursion_answer_as_the_state_model() {
    // Unnamed verbs in programs with calls (VS-recurse-b): an open
    // recursion is a verb's boundary, so the call fails and the caller
    // backtracks, as `verbs::boundary` stops at the call frame
    // (`spec::verb_boundary`). #1475's example: on `a`,
    // `(?1)|a|((*COMMIT)b)` matches `a` (the model used to answer
    // `(*COMMIT)`'s outcome). A verb outside every recursion still ends
    // the attempt, and a `(*THEN)` inside a called group's alternative
    // stops at the alternative. The census's verb programs are among the
    // rows.
    let seen = agree(b"(?1)|a|((*COMMIT)b)", 0, b"ab", 4);
    assert!(seen.verb_call > 0, "{seen:?}");
    for (pattern, alphabet, max) in [
        (&b"(a(*COMMIT)b){0}a(?1)|aac"[..], &b"abc"[..], 5),
        (b"(?:(a(*PRUNE)b)){0}(?:(?1)|ac)", b"abc", 5),
        (b"(?:(a(*SKIP)b)){0}(?:(?1)|ac)", b"abc", 5),
        (b"(?1)(A(*COMMIT)|B)D", b"ABD", 5),
        (b"(X(*THEN)Y|AB){0}(?1)", b"ABXY", 4),
        (b"(a(*COMMIT)b|c(?1))d|a", b"abcd", 5),
    ] {
        let seen = agree(pattern, 0, alphabet, max);
        assert!(
            seen.rec_call > 0 && seen.verb_call + seen.verb_other + seen.verb_none > 0,
            "{:?}: {seen:?}",
            String::from_utf8_lossy(pattern)
        );
    }
    let seen = agree(b"(a(*COMMIT)b|c(?1))d|a", 0, b"abcd", 5);
    assert!(seen.verb_call > 0 && seen.verb_none > 0, "{seen:?}");
    let seen = agree(b"(X(*THEN)Y|AB){0}(?1)", 0, b"ABXY", 4);
    assert!(seen.verb_other > 0, "{seen:?}");
}

/// `levels::gnode`: a called group's node in a chain.
fn gnode(g: u32) -> i64 {
    -(g as i64) - 2
}

/// `levels::grow`: `d` is `c`, or `c` with one more group's node not
/// already in it.
fn grow(c: &[i64], d: &[i64]) -> bool {
    d == c
        || (d.len() == c.len() + 1
            && d[..c.len()] == *c
            && d[c.len()] <= -2
            && !c.contains(&d[c.len()]))
}

/// The moves `levels::chain_moves` constrains from instruction `k` with
/// chain `c`: each target, the chain it grows from, and whether the
/// target's chain must be that chain exactly (a lookaround's `LookEnd`).
/// `None` where the instruction's own condition fails (an `AtomicEnd`
/// whose chain does not end with an `AtomicStart`, a `GroupEnd` whose
/// chain does not end with its group's node).
#[allow(clippy::type_complexity)]
fn chain_moves(
    p: &Program<u8>,
    ch: &[Option<Vec<i64>>],
    k: usize,
    c: &[i64],
) -> Option<Vec<(usize, Vec<i64>, bool)>> {
    use crate::linear::native::btenc::{look_g_x, look1_x};
    use crate::linear::native::btscope::verb_kind_x;
    let same = |t: usize| (t, c.to_vec(), false);
    let pushed = || {
        let mut d = c.to_vec();
        d.push(i64::try_from(k).unwrap());
        d
    };
    Some(match p.insts[k] {
        Inst::Jump(t) => vec![same(t as usize)],
        Inst::Split { first, second } => vec![same(first as usize), same(second as usize)],
        Inst::Cond { no, .. } => vec![same(k + 1), same(no as usize)],
        Inst::Repeat { exit, .. } | Inst::NullCheck { exit, .. } => {
            vec![same(k + 1), same(exit as usize)]
        }
        Inst::Fail | Inst::Match | Inst::LookEnd => vec![],
        Inst::RepeatOne { .. } => vec![same(k + 2)],
        Inst::AtomicStart => vec![(k + 1, pushed(), false)],
        Inst::AtomicEnd => {
            let o = usize::try_from(*c.last()?).ok()?;
            if !matches!(p.insts.get(o), Some(Inst::AtomicStart)) {
                return None;
            }
            vec![(k + 1, ch[o].clone()?, false)]
        }
        Inst::LookStart { end, .. } => {
            if look_g_x(p, k) {
                vec![
                    (k + 1, pushed(), false),
                    (end as usize, pushed(), true),
                    same(end as usize + 1),
                ]
            } else if look1_x(p, k) {
                vec![same(k + 3)]
            } else {
                vec![]
            }
        }
        Inst::Recurse { .. } => vec![same(k + 1)],
        Inst::GroupEnd { group } => {
            if !c.contains(&gnode(group)) {
                vec![same(k + 1)]
            } else if c.last() != Some(&gnode(group)) {
                return None;
            } else {
                vec![(k + 1, c[..c.len() - 1].to_vec(), false)]
            }
        }
        Inst::Verb { .. } => {
            if verb_kind_x(p, k) != 0 {
                vec![same(k + 1)]
            } else {
                vec![]
            }
        }
        _ => vec![same(k + 1)],
    })
}

/// `levels::chain_ok` of `ch`, the Verus definition's mirror: instruction
/// 0's chain has no opener, every move's target is an instruction whose
/// chain `grow`s from the move's (equal for a lookaround's `LookEnd`),
/// and a call's target's chain holds its group's node with no opener
/// after the last one.
fn chain_check(p: &Program<u8>, ch: &[Vec<i64>]) -> bool {
    let n = p.insts.len();
    if ch.len() != n || (n > 0 && ch[0].iter().any(|&x| x >= 0)) {
        return false;
    }
    let opt: Vec<Option<Vec<i64>>> = ch.iter().cloned().map(Some).collect();
    (0..n).all(|k| {
        let Some(moves) = chain_moves(p, &opt, k, &ch[k]) else {
            return false;
        };
        let call_ok = match p.insts[k] {
            Inst::Recurse { group, target, .. } => {
                // VS-accept-c: and the `GroupEnd` an `(*ACCEPT)` inside the
                // call returns through (`spec::accept_ret`), where there is
                // one, has the group's node last (`levels::acc_ret_ok`).
                let end = |from: usize| (from..n).find(|&e| p.insts[e] == Inst::GroupEnd { group });
                let ret = end(target as usize).or_else(|| end(0));
                // BT-rec-shared: the target's chain holds the group's
                // node with no opener after its last (`levels::call_in`).
                ch.get(target as usize).is_some_and(|d| {
                    d.iter()
                        .rposition(|&x| x == gnode(group))
                        .is_some_and(|i| d[i + 1..].iter().all(|&x| x < 0))
                }) && ret.is_none_or(|e| ch[e].last() == Some(&gnode(group)))
            }
            _ => true,
        };
        call_ok
            && moves.iter().all(|(t, base, exact)| {
                ch.get(*t)
                    .is_some_and(|d| if *exact { d == base } else { grow(base, d) })
            })
    })
}

/// A chain map for `p` (`levels::chain_ok`), if following the moves
/// builds one: from instruction 0, then from each instruction no move
/// reached (a `(?(DEFINE)` group, a `{0}` item jumped over), with the
/// chain before it. An edge into a called group's first instruction, and
/// such an instruction reached no other way, opens the group's node.
/// `chain_check` decides.
fn chain_map(p: &Program<u8>) -> Option<Vec<Vec<i64>>> {
    let n = p.insts.len();
    // Each target's calling groups, ascending: the outer's node first
    // (BT-rec-shared, `(?R)` and a group starting at instruction 0).
    let mut targets: Vec<std::collections::BTreeSet<u32>> = vec![Default::default(); n];
    for inst in &p.insts {
        if let Inst::Recurse { group, target, .. } = *inst {
            targets.get_mut(target as usize)?.insert(group);
        }
    }
    let enter = |t: usize, mut d: Vec<i64>| {
        for &g in &targets[t] {
            if !d.contains(&gnode(g)) {
                d.push(gnode(g));
            }
        }
        d
    };
    let mut ch: Vec<Option<Vec<i64>>> = vec![None; n];
    let mut work: Vec<usize> = Vec::new();
    for s in 0..n {
        if ch[s].is_some() {
            continue;
        }
        let before = if s == 0 {
            Vec::new()
        } else {
            ch[s - 1].clone().unwrap_or_default()
        };
        ch[s] = Some(enter(s, before));
        work.push(s);
        while let Some(k) = work.pop() {
            let c = ch[k].clone()?;
            let Some(moves) = chain_moves(p, &ch, k, &c) else {
                continue;
            };
            for (t, base, exact) in moves {
                if t >= n || ch[t].is_some() {
                    continue;
                }
                ch[t] = Some(if exact { base } else { enter(t, base) });
                work.push(t);
            }
        }
    }
    let ch: Vec<Vec<i64>> = ch.into_iter().collect::<Option<_>>()?;
    chain_check(p, &ch).then_some(ch)
}

// The census VS-recurse asks for: of the VM programs of testinput1, 2, 4
// and 5 with a call (`Inst::Recurse`), how many would be of
// `spec::specified_cv`'s kinds with `Recurse` and `GroupEnd` admitted
// (#1475 admits them; `vm_run_cv` specifies them now), how many of those
// carry a memo plan, how many have no group the state model runs as a
// cut and no verb (the first admission #1475 plans), and what keeps the
// rest out. `admitted` counts those `specified_cv` admits since
// VS-recurse-b (`spec::rec_ready`): a chain map (`levels::chained`, its
// mirror `chain_map`; since the fourth slice atomic groups and
// lookarounds beside recursion are admitted, `admitted_cut` counting the
// programs with one; an unnamed verb is admitted since the second slice,
// `admitted_verbs` counting those with one), and every return list one of
// the program's.
#[test]
fn recurse_census() {
    use crate::linear::native::btenc::look_g_x;
    use crate::options::{CASELESS, DOTALL, DUPNAMES, EXTENDED, MULTILINE, UCP, UTF};
    use std::collections::BTreeMap;
    let (mut total, mut kept, mut memo, mut plain, mut admitted) = (0, 0, 0, 0, 0);
    let mut admitted_verbs = 0;
    let (mut no_cut_total, mut cut_total) = (0, 0);
    let mut cut_chained: Vec<String> = Vec::new();
    let mut unchained: Vec<String> = Vec::new();
    let mut per_file: BTreeMap<u32, (usize, usize)> = BTreeMap::new();
    let mut refused: BTreeMap<String, usize> = BTreeMap::new();
    let mut cuts: BTreeMap<&str, usize> = BTreeMap::new();
    for file in [1, 2, 4, 5] {
        let tf = cg_pcre2_testdata::load(file).unwrap();
        'block: for block in &tf.blocks {
            let (Ok(pattern), Ok(mods)) = (&block.pattern, &block.modifiers) else {
                continue;
            };
            let mut options = 0;
            for m in mods {
                let bit = match m.name {
                    "caseless" => CASELESS,
                    "multiline" => MULTILINE,
                    "dotall" => DOTALL,
                    "extended" => EXTENDED,
                    "dupnames" => DUPNAMES,
                    "utf" => UTF,
                    "ucp" => UCP,
                    _ => continue 'block,
                };
                if m.off {
                    options &= !bit;
                } else {
                    options |= bit;
                }
            }
            let Ok(re) = Regex::new_tiered_up(pattern, &CompileOptions::with_options(options))
            else {
                continue;
            };
            let Some(vm) = re.program().vm() else {
                continue;
            };
            let p: &Program<u8> = vm;
            if !p.insts.iter().any(|i| matches!(i, Inst::Recurse { .. })) {
                continue;
            }
            total += 1;
            let e = per_file.entry(file).or_default();
            e.0 += 1;
            // The program with its recursion's instructions taken as
            // admitted (a `Jump` is of `specified_cv`'s kinds).
            let q = Program {
                insts: p
                    .insts
                    .iter()
                    .map(|i| match i {
                        Inst::Recurse { .. } | Inst::GroupEnd { .. } => Inst::Jump(0),
                        x => *x,
                    })
                    .collect(),
                ..p.clone()
            };
            match cv_kinds(&q) {
                None => {
                    kept += 1;
                    e.1 += 1;
                    // As in `count_census`: a plan with points runs
                    // where no `specified_cv` clause speaks.
                    if vm.memo_plan().points() != 0 {
                        memo += 1;
                    }
                    let cut = (0..p.insts.len()).find_map(|k| match p.insts[k] {
                        Inst::AtomicStart => Some("AtomicStart"),
                        Inst::LookStart { .. } if look_g_x(p, k) => Some("LookStart"),
                        Inst::Verb { .. } => Some("Verb"),
                        _ => None,
                    });
                    match cut {
                        Some(k) => *cuts.entry(k).or_default() += 1,
                        None => plain += 1,
                    }
                    let no_cut = !p.insts.iter().any(|i| {
                        matches!(
                            i,
                            Inst::AtomicStart
                                | Inst::AtomicEnd
                                | Inst::LookStart { .. }
                                | Inst::LookEnd
                        )
                    });
                    let verbs = p.insts.iter().any(|i| matches!(i, Inst::Verb { .. }));
                    let lists_ok = p.insts.iter().all(|i| match i {
                        Inst::Recurse {
                            returns: Some(l), ..
                        } => (*l as usize) < p.lists.len(),
                        _ => true,
                    });
                    // VS-recurse-b: the chain map (`levels::chain_ok`)
                    // the admission asks for (`spec::rec_ready`).
                    let chained = chain_map(p).is_some();
                    if lists_ok {
                        if no_cut {
                            no_cut_total += 1;
                        } else {
                            cut_total += 1;
                        }
                        if chained {
                            admitted += 1;
                            if verbs {
                                admitted_verbs += 1;
                            }
                            if !no_cut {
                                cut_chained.push(format!("{pattern:?}"));
                            }
                        } else {
                            unchained.push(format!("{pattern:?}"));
                        }
                    }
                }
                Some(kind) => *refused.entry(kind).or_default() += 1,
            }
        }
    }
    eprintln!(
        "recurse census: {total} programs with a call, {kept} of specified_cv's kinds with \
         Recurse and GroupEnd admitted, {memo} of those with a memo plan, {plain} with no group \
         the state model runs and no verb (per file, programs and kept: {per_file:?}); with a \
         group or verb: {cuts:?}; refused: {refused:?}; admitted by specified_cv: {admitted}, \
         {admitted_verbs} of them with a verb"
    );
    eprintln!(
        "recurse census, chain maps (levels::chain_ok): of the {no_cut_total} with no atomic \
         group or lookaround and every return list the program's, all but {} admitted; {} of \
         the {cut_total} with one admitted: {cut_chained:?}; without a map: {unchained:?}",
        unchained.len(),
        cut_chained.len()
    );
    assert!(kept > 0 && memo <= kept && plain <= kept && kept <= total);
    assert!(admitted > 0 && admitted <= kept && admitted_verbs <= admitted);
    // The figures VS4l.md ("Census") and docs/jit.md cite: a change that
    // moves them updates those docs too. VS-prop (#1791) admits 2 more,
    // with a property (verus/theorems/VS4r-prop.md, which supersedes
    // VS4l.md's 130).
    assert_eq!(total, 160, "programs with a call");
    assert_eq!(admitted, 132, "admitted by specified_cv");
    assert_eq!(admitted_verbs, 9, "admitted with a verb");
    assert_eq!(
        cut_chained.len(),
        24,
        "admitted with an atomic group or a lookaround"
    );
    // Every program of the kinds with its return lists the program's has
    // a chain map (the compiler's nesting), so `rec_ready` admits each.
    assert!(admitted == no_cut_total + cut_total && cut_chained.len() == cut_total);
    assert!(unchained.is_empty());
}

/// The chain map's check (`levels::chain_ok`'s mirror) holds of the maps
/// `chain_map` builds for programs with calls inside atomic groups and
/// lookarounds, and refuses the maps that drop what the proof reads: one
/// without the called groups' nodes (a `GroupEnd` then has no node to
/// close, so a return could leave a mark of its level open), one without
/// the openers (an `AtomicEnd` or a `LookEnd` then has no opener of its
/// level), and one whose edge opens a group's node it already holds.
#[test]
fn chain_maps_check_the_nesting() {
    for pattern in [
        &b"(?>(a)b)(?1)"[..],
        b"(a(?>b(?1)?c))",
        b"(?=(a))(?1)b",
        b"(?<!x(?1))(y)",
        b"(?>a(?R)?b)",
    ] {
        let re = Regex::new_tiered_up(pattern, &CompileOptions::with_options(0)).unwrap();
        let p: &Program<u8> = re.program().vm().unwrap();
        let ch = chain_map(p).unwrap_or_else(|| panic!("no chain map for {pattern:?}"));
        assert!(chain_check(p, &ch));
        let strip = |keep: fn(i64) -> bool| -> Vec<Vec<i64>> {
            ch.iter()
                .map(|c| c.iter().copied().filter(|&x| keep(x)).collect())
                .collect()
        };
        let has_group_end = p.insts.iter().any(|i| matches!(i, Inst::GroupEnd { .. }));
        if has_group_end {
            assert!(!chain_check(p, &strip(|x| x >= 0)), "{pattern:?}");
        }
        assert!(!chain_check(p, &strip(|x| x < 0)), "{pattern:?}");
        // A node opened twice on the edge into a called group's start.
        let mut twice = ch.clone();
        let k = (0..p.insts.len())
            .find(|&k| ch[k].last().is_some_and(|&x| x <= -2))
            .unwrap();
        let x = *ch[k].last().unwrap();
        twice[k].push(x);
        assert!(!chain_check(p, &twice), "{pattern:?}");
    }
}
