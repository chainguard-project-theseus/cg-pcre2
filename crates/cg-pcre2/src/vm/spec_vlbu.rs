//! Variable-length UTF lookbehinds in the state model (VS-vlb-u, #1967;
//! proof and spec only).
//!
//! `spec_vlb::look_v_at` runs an atomic `(?<=...)` or `(?<!...)` whose
//! body matches `min..=max` characters with `min < max`. Outside UTF mode
//! a character is a unit: the longest try starts `spec_vlb::vlb_chars`
//! units back and each retry one unit later. In UTF mode the VM walks
//! back by characters (`assert::step_back`, `spec::back_from`) and each
//! retry moves one character on (`Machine::next_char_end`); the state
//! model does the same, for lookbehinds of at most
//! `btlookn::LOOKN_MAX` characters ([`vlbu_max`], the bound the native
//! code's wide guard will take, BT-vlb-u):
//!
//! - [`vlb_walk`]: where the longest try starts and how many characters
//!   it took, `spec_vlb::vlb_step`'s and `assert::vlb::vlb_started`'s;
//! - [`vlb_next`]: where the next try starts, `spec_vlb::retry_step`'s
//!   and `assert::vlb::retried`'s.
//!
//! Outside UTF mode both are what they were ([`lemma_vlb_walk`],
//! [`lemma_vlb_next`]). Native code takes a UTF one with the bail
//! class's guard (BT-vlb-u, JIT-LOOK-vlbu.md): `vm::bt::utf_looks`
//! admits a `spec_vlb::look_v_at` lookbehind in a program with no verb
//! of any kind and no recursion (JIT-UTF-vlbu-e.md).

use vstd::prelude::*;

#[cfg(verus_keep_ghost)]
use super::exec::{CodeUnit, Machine, view_c};
#[cfg(verus_keep_ghost)]
use super::prog::Program;
#[cfg(verus_keep_ghost)]
use super::spec::{AttemptView, ChoiceC, Config, across_char_spec, back_from};

verus! {

/// A UTF lookbehind at `pc` the state model runs as a variable-length one
/// (VS-vlb-u): of at most `btlookn::LOOKN_MAX` characters.
/// `spec_vlb::look_v_at`'s UTF disjunct.
pub(crate) open spec fn vlbu_max<U>(prog: Program<U>, pc: int) -> bool {
    super::spec_vlb::behind_max(prog, pc) <= crate::linear::native::btlookn::LOOKN_MAX
}

/// Where a variable-length lookbehind of up to `max` characters at `c`
/// starts its longest try, and how many characters it walked back
/// (`assert::step_back`): outside UTF mode `spec_vlb::vlb_chars` units
/// back, a character a unit; in UTF mode the VM's walk by characters,
/// `spec::back_from`. Opaque, so that the step's provers
/// (`assert::split::behind_open`) do not unfold the walk;
/// [`lemma_vlb_walk_def`] states it.
#[verifier::opaque]
pub(crate) open spec fn vlb_walk<U: CodeUnit>(prog: Program<U>, v: AttemptView<U>, c: Config, max: int) -> (int, int) {
    if prog.utf {
        back_from(prog, v, c.pos, max)
    } else {
        (c.pos - super::spec_vlb::vlb_chars(v, c, max), super::spec_vlb::vlb_chars(v, c, max))
    }
}

/// Where the try after one that started at `pos` (below the subject's
/// end) starts (`assert::retry`, `Machine::next_char_end`): a unit on
/// outside UTF mode, a character on in it.
pub(crate) open spec fn vlb_next<U: CodeUnit>(prog: Program<U>, v: AttemptView<U>, pos: int) -> int {
    if prog.utf {
        across_char_spec(v.s, pos + 1)
    } else {
        pos + 1
    }
}

/// What [`vlb_walk`] is.
pub(crate) proof fn lemma_vlb_walk_def<U: CodeUnit>(prog: Program<U>, v: AttemptView<U>, c: Config, max: int)
    ensures
        vlb_walk(prog, v, c, max) == if prog.utf {
            back_from(prog, v, c.pos, max)
        } else {
            (c.pos - super::spec_vlb::vlb_chars(v, c, max), super::spec_vlb::vlb_chars(v, c, max))
        },
{
    reveal(vlb_walk);
}

/// The VM's walk back from the machine `a`'s position, as
/// `assert::step_back` gives it to `assert::split::behind_open` and
/// `behind_short` (`start + chars` the position outside UTF mode, with
/// `chars` as many as `max` or as there are above the floor; in UTF
/// mode `spec::back_from`'s), is [`vlb_walk`]'s from its configuration.
pub(crate) proof fn lemma_walk_m<'a, 's, U: CodeUnit>(a: &Machine<'a, 's, U>, start: int, chars: int, max: u32)
    requires
        !a.prog.utf ==> start + chars == a.pos && ({
            let room = if a.floor <= a.pos {
                a.pos - a.floor
            } else {
                0
            };
            chars == if max <= room {
                max as int
            } else {
                room
            }
        }),
        a.prog.utf ==> (start, chars) == back_from(*a.prog, view_c(a), a.pos as int, max as int),
    ensures
        (start, chars) == vlb_walk(*a.prog, view_c(a), a.config(), max as int),
{
    reveal(vlb_walk);
}

/// What [`vlb_walk`] says: it takes at most `max` characters and starts
/// at or before the position, at or past the floor (at the position
/// below the floor, having taken none); outside UTF mode, `vlb_chars`
/// units back.
pub(crate) proof fn lemma_vlb_walk<U: CodeUnit>(prog: Program<U>, v: AttemptView<U>, c: Config, max: int)
    requires
        0 <= v.floor,
        0 <= max,
    ensures
        ({
            let (start, chars) = vlb_walk(prog, v, c, max);
            &&& 0 <= chars <= max
            &&& start <= c.pos
            &&& v.floor <= c.pos ==> v.floor <= start
            &&& c.pos < v.floor ==> start == c.pos && chars == 0
            &&& !prog.utf ==> chars == super::spec_vlb::vlb_chars(v, c, max) && start == c.pos - chars
        }),
{
    reveal(vlb_walk);
    if prog.utf {
        let f = if v.floor <= c.pos {
            v.floor
        } else {
            c.pos
        };
        let inv = prog.compile_options & crate::options::MATCH_INVALID_UTF != 0;
        if 0 <= f {
            super::spec::lemma_back_short(v.s, f, c.pos, 0, max, inv);
        }
        super::spec_lbu::lemma_back_place(v.s, f, c.pos, 0, max, inv);
        if c.pos < v.floor {
            reveal_with_fuel(super::spec::back_spec, 1);
        }
        if c.pos < 0 {
            reveal_with_fuel(super::spec::back_spec, 1);
        }
    }
}

/// [`lemma_vlb_walk`] for the lookbehind at `c`'s `pc`, returning the
/// walk (`witness::lemma_vlb_v_matched`'s `LookStart`).
pub(crate) proof fn lemma_vlb_walk_at<U: CodeUnit>(prog: Program<U>, v: AttemptView<U>, c: Config) -> (r: (int, int))
    requires
        0 <= v.floor,
    ensures
        r == vlb_walk(prog, v, c, super::spec_vlb::behind_max(prog, c.pc)),
        0 <= r.1 <= super::spec_vlb::behind_max(prog, c.pc),
        r.0 <= c.pos,
        v.floor <= c.pos ==> v.floor <= r.0,
        c.pos < v.floor ==> r.0 == c.pos && r.1 == 0,
{
    let max = super::spec_vlb::behind_max(prog, c.pc);
    lemma_vlb_walk(prog, v, c, max);
    vlb_walk(prog, v, c, max)
}

/// What [`vlb_next`] says, from a position below the subject's end: past
/// it, within the subject; outside UTF mode a unit on; and it is the
/// VM's `next_char_end`'s (`spec::next_char_end_spec`).
pub(crate) proof fn lemma_vlb_next<U: CodeUnit>(prog: Program<U>, v: AttemptView<U>, pos: int)
    requires
        0 <= pos < v.s.len(),
    ensures
        pos < vlb_next(prog, v, pos) <= v.s.len(),
        !prog.utf ==> vlb_next(prog, v, pos) == pos + 1,
        super::spec::next_char_end_spec(v.s, prog.utf, pos) == Some(vlb_next(prog, v, pos)),
{
    super::spec::lemma_across_ge(v.s, pos + 1);
    super::witness::lemma_across_le(v.s, pos + 1);
}

/// [`lemma_vlb_next`], returning the next try's start
/// (`witness::lemma_retry_v_matched`): from a position at or past 0, below
/// the subject's end, it is past the position and within the subject.
pub(crate) proof fn lemma_vlb_next_at<U: CodeUnit>(prog: Program<U>, v: AttemptView<U>, pos: int) -> (r: int)
    ensures
        r == vlb_next(prog, v, pos),
        0 <= pos < v.s.len() ==> pos < r <= v.s.len(),
{
    if 0 <= pos < v.s.len() {
        lemma_vlb_next(prog, v, pos);
    }
    vlb_next(prog, v, pos)
}

/// [`lemma_vlb_next`] over the machine `a`'s view (`assert::retry`): the
/// VM's `next_char_end` from `start`, below the subject's end, is
/// [`vlb_next`].
pub(crate) proof fn lemma_retry_next<'a, 's, U: CodeUnit>(a: &Machine<'a, 's, U>, start: int)
    ensures
        view_c(a).s == a.input.subject@,
        0 <= start < a.input.subject@.len() ==> super::spec::next_char_end_spec(a.input.subject@, a.prog.utf, start) == Some(
            vlb_next(*a.prog, view_c(a), start),
        ),
{
    if 0 <= start < a.input.subject@.len() {
        lemma_vlb_next(*a.prog, view_c(a), start);
    }
}

// ---- Over units below 0x80 (BT-vlb-u, the native code's read set) ----
//
// With the bail class the native code's wide guard reads the units a
// variable-length UTF lookbehind walks back over, and the unit a retry
// moves onto, and bails at one at or above 0x80. Over units below 0x80
// a character is a unit, so the walk and the retry are the ones outside
// UTF mode ([`lemma_vlb_walk_ascii`], [`lemma_vlb_next_ascii`]), and so
// are the steps ([`lemma_vlb_step_ascii`], [`lemma_retry_step_ascii`]):
// the code of `btsim::nonutf(p)` answers for `p` (`btutf`'s bridge).

/// The units from `pos - m` to before `pos` are below 0x80, within the
/// subject.
pub(crate) open spec fn units_below<U: CodeUnit>(s: Seq<U>, pos: int, m: int) -> bool {
    forall|j: int| pos - m <= j < pos ==> 0 <= j < s.len() && (#[trigger] s[j]).spec_value() < 0x80
}

/// Every lookbehind `p` runs as a variable-length one outside UTF mode it
/// runs as one in its own mode: in UTF mode, of at most
/// `btlookn::LOOKN_MAX` characters ([`vlbu_max`]).
pub(crate) open spec fn vlbu_prog<U>(p: Program<U>) -> bool {
    forall|k: int|
        #![trigger super::spec_vlb::look_v_at(p, k)]
        super::spec_vlb::look_v_at(Program { utf: false, ..p }, k) ==> super::spec_vlb::look_v_at(p, k)
}

/// [`vlbu_prog`] makes [`look_v_at`](super::spec_vlb::look_v_at) the same
/// in both modes.
pub(crate) proof fn lemma_vlbu_prog<U>(p: Program<U>, k: int)
    requires
        vlbu_prog(p),
    ensures
        super::spec_vlb::look_v_at(p, k) == super::spec_vlb::look_v_at(Program { utf: false, ..p }, k),
{
    assert(super::spec_vlb::look_v_at(p, k) ==> super::spec_vlb::look_v_at(Program { utf: false, ..p }, k));
}

/// `spec::back_spec` from `from - n`, `n` characters taken, over the `m`
/// units below 0x80 before `from` (`m` the longest length, or as many as
/// there are above the floor `f`), steps back one unit a character: it
/// ends `m` units back with `m` characters. `spec::lemma_back_ascii` with
/// the walk clamped to the floor.
pub(crate) proof fn lemma_back_clamped<U: CodeUnit>(s: Seq<U>, f: int, from: int, n: int, max: int, invalid: bool)
    requires
        0 <= f <= from <= s.len(),
        0 <= max,
        ({
            let m = if max <= from - f {
                max
            } else {
                from - f
            };
            &&& 0 <= n <= m
            &&& units_below(s, from, m)
        }),
    ensures
        ({
            let m = if max <= from - f {
                max
            } else {
                from - f
            };
            super::spec::back_spec(s, f, from - n, n, max, invalid) == (from - m, m)
        }),
    decreases max - n,
{
    let m = if max <= from - f {
        max
    } else {
        from - f
    };
    if n < m {
        let x = from - n - 1;
        assert(from - m <= x < from);
        assert(0 <= x < s.len() && s[x].spec_value() < 0x80);
        U::lemma_unit_ascii(s[x]);
        U::lemma_ascii_char(s, x);
        assert(super::spec::back_char_spec(s, x, f) == x);
        lemma_back_clamped(s, f, from, n + 1, max, invalid);
        assert(from - (n + 1) == x);
    } else {
        assert(n == m);
        assert(!(n < max && from - n > f));
    }
}

/// [`vlb_walk`] over units below 0x80: the `spec_vlb::vlb_chars` units
/// before the position below 0x80, it is the walk outside UTF mode.
pub(crate) proof fn lemma_vlb_walk_ascii<U: CodeUnit>(p: Program<U>, v: AttemptView<U>, c: Config, max: int)
    requires
        0 <= v.floor,
        0 <= max,
        c.pos <= v.s.len(),
        units_below(v.s, c.pos, super::spec_vlb::vlb_chars(v, c, max)),
    ensures
        vlb_walk(p, v, c, max) == vlb_walk(Program { utf: false, ..p }, v, c, max),
        vlb_walk(p, v, c, max) == (
            c.pos - super::spec_vlb::vlb_chars(v, c, max),
            super::spec_vlb::vlb_chars(v, c, max),
        ),
{
    reveal(vlb_walk);
    if p.utf && v.floor <= c.pos {
        let inv = p.compile_options & crate::options::MATCH_INVALID_UTF != 0;
        lemma_back_clamped(v.s, v.floor, c.pos, 0, max, inv);
    } else if p.utf {
        reveal_with_fuel(super::spec::back_spec, 1);
    }
}

/// [`vlb_next`] onto a unit below 0x80 (or the subject's end) is a unit
/// on, as outside UTF mode.
pub(crate) proof fn lemma_vlb_next_ascii<U: CodeUnit>(p: Program<U>, v: AttemptView<U>, pos: int)
    requires
        0 <= pos,
        pos + 1 < v.s.len() ==> v.s[pos + 1].spec_value() < 0x80,
    ensures
        vlb_next(p, v, pos) == pos + 1,
        vlb_next(p, v, pos) == vlb_next(Program { utf: false, ..p }, v, pos),
{
    if pos + 1 < v.s.len() {
        U::lemma_unit_ascii(v.s[pos + 1]);
    }
}

/// [`spec_vlb::vlb_step`](super::spec_vlb::vlb_step) in a [`vlbu_prog`]
/// program steps alike in both modes where its start's walk reads units
/// below 0x80 (an end reads none).
pub(crate) proof fn lemma_vlb_step_ascii<U: CodeUnit>(p: Program<U>, v: AttemptView<U>, c: Config, stack: Seq<ChoiceC>)
    requires
        vlbu_prog(p),
        0 <= v.floor,
        c.pos <= v.s.len(),
        units_below(v.s, c.pos, super::spec_vlb::vlb_chars(v, c, super::spec_vlb::behind_max(p, c.pc))),
    ensures
        super::spec_vlb::vlb_step(p, v, c, stack) == super::spec_vlb::vlb_step(Program { utf: false, ..p }, v, c, stack),
{
    let q = Program { utf: false, ..p };
    reveal(super::spec_vlb::vlb_step);
    lemma_vlbu_prog(p, c.pc);
    let max = super::spec_vlb::behind_max(p, c.pc);
    assert(super::spec_vlb::behind_max(q, c.pc) == max);
    assert(super::spec_vlb::behind_min(q, c.pc) == super::spec_vlb::behind_min(p, c.pc));
    if super::spec_vlb::look_v_at(p, c.pc) {
        lemma_vlb_walk_ascii(p, v, c, max);
    }
    let i = super::spec::top_mark(stack, true);
    if 0 <= i < stack.len() {
        if let ChoiceC::Mark(m, k) = stack[i] {
            lemma_vlbu_prog(p, m.pc);
            assert(super::spec::mark_neg(p, m, k) == super::spec::mark_neg(q, m, k));
        }
    }
}

/// [`spec_vlb::retry_step`](super::spec_vlb::retry_step) onto a unit
/// below 0x80 (or the subject's end) steps alike in both modes.
pub(crate) proof fn lemma_retry_step_ascii<U: CodeUnit>(
    p: Program<U>,
    v: AttemptView<U>,
    x: Config,
    left: int,
    below: Seq<ChoiceC>,
)
    requires
        0 <= x.pos,
        x.pos + 1 < v.s.len() ==> v.s[x.pos + 1].spec_value() < 0x80,
    ensures
        super::spec_vlb::retry_step(p, v, x, left, below) == super::spec_vlb::retry_step(
            Program { utf: false, ..p },
            v,
            x,
            left,
            below,
        ),
{
    reveal(super::spec_vlb::retry_step);
    lemma_vlb_next_ascii(p, v, x.pos);
}

// ---- The read set's windows (BT-vlb-u part c, #2005) ----
//
// The read-set bridge (`btutf::reads_ascii`) reads a variable-length
// lookbehind's units once, at its `LookStart` ([`vlb_window`]): the
// units its longest try walks back over, and, for one with an empty
// length, the unit at the position, where the retry for that length
// starts. Every retry choice point it pushes then carries what its later
// tries' `vlb_next` read ([`retry_ok`], `btutf::frame_ok`), so a retry
// reads no unit of its own.

/// The retry choice point whose try starts at `pos`, `left` shorter
/// lengths after it: every unit from past `pos` to `pos + left` within
/// the subject, where its later tries start, is below 0x80.
pub(crate) open spec fn retry_ok<U: CodeUnit>(s: Seq<U>, pos: int, left: int) -> bool {
    forall|j: int| pos < j <= pos + left && 0 <= j < s.len() ==> (#[trigger] s[j]).spec_value() < 0x80
}

/// What a variable-length lookbehind's `LookStart` at `c` of `p` reads
/// (BT-vlb-u): the `spec_vlb::vlb_chars` units before the position below
/// 0x80, and with an empty length (`behind_min` 0) the unit at the
/// position too, below the subject's end; the position within the
/// subject (as every place of the code's run is).
pub(crate) open spec fn vlb_window<U: CodeUnit>(p: Program<U>, v: AttemptView<U>, c: Config) -> bool {
    &&& c.pos <= v.s.len()
    &&& units_below(v.s, c.pos, super::spec_vlb::vlb_chars(v, c, super::spec_vlb::behind_max(p, c.pc)))
    &&& super::spec_vlb::behind_min(p, c.pc) == 0 && 0 <= c.pos < v.s.len() ==> v.s[c.pos].spec_value() < 0x80
}

/// [`lemma_retry_step_ascii`] with any length left: from a retry choice
/// point of [`retry_ok`], `spec_vlb::retry_step` steps alike in both
/// modes (with no length left it backtracks in both, whatever the next
/// unit).
pub(crate) proof fn lemma_retry_step_same<U: CodeUnit>(
    p: Program<U>,
    v: AttemptView<U>,
    x: Config,
    left: int,
    below: Seq<ChoiceC>,
)
    requires
        0 <= x.pos,
        retry_ok(v.s, x.pos, left),
    ensures
        super::spec_vlb::retry_step(p, v, x, left, below) == super::spec_vlb::retry_step(
            Program { utf: false, ..p },
            v,
            x,
            left,
            below,
        ),
{
    reveal(super::spec_vlb::retry_step);
    if left >= 1 {
        if x.pos + 1 < v.s.len() {
            assert(v.s[x.pos + 1].spec_value() < 0x80);
        }
        lemma_vlb_next_ascii(p, v, x.pos);
    }
}

/// Where `spec_vlb::retry_step` of a program outside UTF mode goes on,
/// it goes into the body a unit on, with the next retry choice point
/// (while a length is left) at that unit, [`retry_ok`] for one length
/// fewer.
pub(crate) proof fn lemma_retry_push_ok<U: CodeUnit>(
    q: Program<U>,
    v: AttemptView<U>,
    x: Config,
    left: int,
    below: Seq<ChoiceC>,
)
    requires
        !q.utf,
        retry_ok(v.s, x.pos, left),
    ensures
        super::spec_vlb::retry_step(q, v, x, left, below) matches super::spec::GroupNext::Back(st) ==> st == below,
        super::spec_vlb::retry_step(q, v, x, left, below) matches super::spec::GroupNext::Go(n, st) ==> {
            &&& n == super::spec::moved(x, -1 - x.pc, x.pos + 1)
            &&& 1 <= left
            &&& x.pos + 1 <= snap_pos(below)
            &&& st == below || (left >= 2 && st == below.push(ChoiceC::Rep(super::spec::moved(x, x.pc, x.pos + 1), left - 1)))
            &&& retry_ok(v.s, x.pos + 1, left - 1)
        },
{
    reveal(super::spec_vlb::retry_step);
    let c = super::spec::moved(x, -2 - x.pc, x.pos);
    assert(super::spec::moved(c, -2 - c.pc, x.pos + 1) == super::spec::moved(x, x.pc, x.pos + 1));
}

/// The position the topmost choice point of `below` snapshotted (a
/// retry's mark, under it).
pub(crate) open spec fn snap_pos(below: Seq<ChoiceC>) -> int {
    if below.len() > 0 {
        super::spec::snap(below.last()).pos
    } else {
        -1
    }
}

/// Where `spec_vlb::vlb_step` of a program outside UTF mode goes on at a
/// lookbehind's `LookStart` of [`vlb_window`] (from a position within the
/// subject, at or past the floor), it goes past the lookbehind at the
/// position (too few units above the floor, a negative one), or into the
/// body `vlb_chars` units back with the mark pushed and, while a shorter
/// length is left, the retry choice point, [`retry_ok`]; where it
/// backtracks, the stack is kept.
pub(crate) proof fn lemma_vlb_push_ok<U: CodeUnit>(q: Program<U>, v: AttemptView<U>, c: Config, stack: Seq<ChoiceC>)
    requires
        !q.utf,
        super::spec_vlb::look_v_at(q, c.pc),
        0 <= v.floor <= c.pos <= v.s.len(),
        vlb_window(q, v, c),
    ensures
        ({
            let max = super::spec_vlb::behind_max(q, c.pc);
            let min = super::spec_vlb::behind_min(q, c.pc);
            let chars = super::spec_vlb::vlb_chars(v, c, max);
            let start = c.pos - chars;
            let mk = stack.push(ChoiceC::Mark(c, super::spec::MarkKind::Look));
            &&& 0 <= chars <= max
            &&& v.floor <= start <= c.pos
            &&& super::spec_vlb::vlb_step(q, v, c, stack) matches super::spec::GroupNext::Back(st) ==> st == stack
            &&& super::spec_vlb::vlb_step(q, v, c, stack) matches super::spec::GroupNext::Go(n, st) ==> (
                n == super::spec::moved(c, q.insts@[c.pc]->LookStart_end as int + 1, c.pos) && st == stack) || (
                n == super::spec::moved(c, c.pc + 1, start) && min <= chars && (st == mk || (chars - min > 0 && st
                == mk.push(super::spec_vlb::retry_c(c, start, chars - min)))))
            &&& min <= chars ==> retry_ok(v.s, start, chars - min)
        }),
{
    reveal(super::spec_vlb::vlb_step);
    let max = super::spec_vlb::behind_max(q, c.pc);
    let min = super::spec_vlb::behind_min(q, c.pc);
    assert(0 <= min < max);
    lemma_vlb_walk(q, v, c, max);
    let chars = super::spec_vlb::vlb_chars(v, c, max);
    let start = c.pos - chars;
    if min <= chars {
        assert forall|j: int| start < j <= start + (chars - min) && 0 <= j < v.s.len() implies (#[trigger] v.s[j]).spec_value()
            < 0x80 by {
            if j < c.pos {
                assert(c.pos - chars <= j < c.pos);
            } else {
                assert(j == c.pos && min == 0);
            }
        }
    }
}

/// [`lemma_vlb_step_ascii`] over the read set's window: at a
/// lookbehind's `LookStart` of [`vlb_window`], or anywhere else (where
/// `spec_vlb::vlb_step` walks back over nothing), in a [`vlbu_prog`]
/// program, the step is alike in both modes.
pub(crate) proof fn lemma_vlb_step_window<U: CodeUnit>(p: Program<U>, v: AttemptView<U>, c: Config, stack: Seq<ChoiceC>)
    requires
        vlbu_prog(p),
        0 <= v.floor,
        super::spec_vlb::look_v_at(p, c.pc) ==> vlb_window(Program { utf: false, ..p }, v, c),
    ensures
        super::spec_vlb::vlb_step(p, v, c, stack) == super::spec_vlb::vlb_step(Program { utf: false, ..p }, v, c, stack),
{
    let q = Program { utf: false, ..p };
    lemma_vlbu_prog(p, c.pc);
    let max = super::spec_vlb::behind_max(p, c.pc);
    assert(super::spec_vlb::behind_max(q, c.pc) == max);
    if super::spec_vlb::look_v_at(p, c.pc) {
        assert(vlb_window(q, v, c));
        lemma_vlb_step_ascii(p, v, c, stack);
    } else if p.insts@[c.pc] is LookEnd {
        reveal(super::spec_vlb::vlb_step);
        let i = super::spec::top_mark(stack, true);
        if 0 <= i < stack.len() {
            if let ChoiceC::Mark(m, k) = stack[i] {
                lemma_vlbu_prog(p, m.pc);
                assert(super::spec::mark_neg(p, m, k) == super::spec::mark_neg(q, m, k));
            }
        }
    } else {
        reveal(super::spec_vlb::vlb_step);
        assert(!super::spec_vlb::look_v_at(q, c.pc) || !(p.insts@[c.pc] is LookStart));
    }
}

} // verus!
