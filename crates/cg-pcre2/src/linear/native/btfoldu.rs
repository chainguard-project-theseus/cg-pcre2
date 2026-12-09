//! BT-ref-iu (#2035, docs/jit.md 3.10): a caseless `Backref` under UCP
//! outside UTF mode in native backtracking code, through BT-ref-i's
//! template unchanged, with a fold table of Unicode caseless equality
//! in place of the tables' lower-case map (verus/theorems/JIT-UTF-foldu.md).
//!
//! - Outside UTF mode a character is one unit, below 256. Restricted to
//!   those units, Unicode caseless equality (`spec::caseless_eq_spec`)
//!   without Turkish casing or `CASELESS_RESTRICT` falls into classes of
//!   one or two units: every other partner (U+212A, U+017F, U+212B,
//!   U+039C, U+03BC, U+0178, U+1E9E) is above 255. So one 256-entry table
//!   `F` with `F[c] == F[d]` exactly where `d`'s character admits `c`'s
//!   ([`foldu_part`]) decides every pair.
//! - The builder ([`foldu_of`]) gives each unit the least unit of its
//!   class below 256 ([`foldu_spec`]: its upper case where that is below
//!   256). Its postcondition is [`foldu_part`] under every case options
//!   without Turkish casing or `CASELESS_RESTRICT` ([`lemma_foldu_part`]):
//!   the unicode crate's tables evaluated below 256
//!   (`cg_pcre2_unicode::case::lemma_latin1_case`, `by (compute_only)`)
//!   make each unit's class below 256 the unit and at most one other
//!   ([`lemma_foldu_eq`]). `btsim::fold_is` carries [`foldu_tab`] from
//!   `btvalidate::layout_base`, so the shipped path reads only the flags
//!   and options per reference ([`foldu_lay_e`]); nothing checks the
//!   table where code is built. The check [`foldu_ok_x`], which decides
//!   [`foldu_part`] of any table by `btrefw::wclass` (the set
//!   `caseless_eq_spec` admits against `d`, `btrefw::lemma_wclass`), runs
//!   only on the tests' oracle path ([`foldu_lay_x`], under
//!   `btvalidate::layout_x`) and over the tests' table mutants.
//! - The bridge ([`lemma_walk_fold`]): over such a table, the state
//!   model's walk outside UTF mode (`spec::refu_walk(false, ..)`, one
//!   unit a character) is the unit loop's compare (`btrefi::refi_text`),
//!   so the caseless step (`spec::ref_end_k`) is the template's in both
//!   modes ([`lemma_refk_text`]), which `btrefi::lemma_body_refi_on`
//!   takes.

use vstd::prelude::*;

use super::btvalidate::BtLayout;
use crate::vm::prog::Program;

#[cfg(verus_keep_ghost)]
use super::btrefi::{lemma_refi_literal, refi_text};
#[cfg(verus_keep_ghost)]
use super::btrefw::{lemma_wclass, wclass};
#[cfg(verus_keep_ghost)]
use super::btsim::{BtLay, fold_ok};
#[cfg(verus_keep_ghost)]
use crate::vm::spec::{
    AttemptView, Config, caseless_eq_spec, char_at_spec, ref_end_k, ref_span_c, refu_walk,
};
#[cfg(verus_keep_ghost)]
use crate::vm::unicode::CaseOpts;

verus! {

// ---- The table ----

/// The case options [`foldu_part`] is decided under: neither Turkish
/// casing nor `CASELESS_RESTRICT` (`btrefw::wclass`'s premise). Either
/// would need its own class; such a reference stays on the VM.
pub(crate) open spec fn foldu_opts(p: Program<u8>) -> bool {
    &&& p.extra_options & crate::options::EXTRA_TURKISH_CASING == 0
    &&& p.extra_options & crate::options::EXTRA_CASELESS_RESTRICT == 0
}

/// The table `f` decides Unicode caseless equality of the units below
/// 256 under `opts`: the subject's unit `c` matches the group's `d`
/// exactly where their entries agree. Opaque, so the contexts that
/// unfold `btsim::inst_ok` do not see its quantifier; revealed in
/// [`lemma_foldu_part`], [`foldu_ok_x`] and [`lemma_walk_fold`].
#[verifier::opaque]
pub(crate) open spec fn foldu_part(f: Seq<u8>, opts: CaseOpts) -> bool {
    forall|c: int, d: int|
        #![trigger f[c], f[d]]
        0 <= c < 256 && 0 <= d < 256 ==> (f[c] == f[d]) == caseless_eq_spec(c as u32, d as u32, opts)
}

/// What layer 1 asks of a caseless `Backref` under UCP (BT-ref-iu,
/// `btsim::inst_ok`'s arm, beside `btsim::fold_ok`): no bail class (a
/// program outside UTF mode), the program's case options
/// [`foldu_opts`], and a fold table of 256 entries that decides caseless
/// equality ([`foldu_part`]).
pub(crate) open spec fn foldu_lay(p: Program<u8>, l: BtLay) -> bool {
    &&& p.ucp
    &&& !l.bail
    &&& l.fold.len() == 256
    &&& foldu_opts(p)
    &&& foldu_part(l.fold, CaseOpts::spec_from_extra(p.extra_options))
}

/// Unit `u`'s entry in the fold table under UCP: the least unit below 256
/// of its class, which is its upper case where that is below 256 (the
/// small letters of ASCII and of Latin-1 but U+00F7, a unit `0x20`
/// above), and otherwise `u` ([`lemma_foldu_eq`]).
pub(crate) open spec fn foldu_spec(u: int) -> int {
    if 0x61 <= u <= 0x7a || (0xe0 <= u <= 0xfe && u != 0xf7) {
        u - 0x20
    } else {
        u
    }
}

/// `f` is [`foldu_of`]'s table: 256 entries, each [`foldu_spec`]'s.
/// What `btsim::fold_is` holds of a layout under UCP. Opaque, so the
/// contexts that carry `fold_is` do not see its quantifier.
#[verifier::opaque]
pub(crate) open spec fn foldu_tab(f: Seq<u8>) -> bool {
    &&& f.len() == 256
    &&& forall|u: int| 0 <= u < 256 ==> #[trigger] f[u] as int == foldu_spec(u)
}

/// A sequence of three is the set of its three.
proof fn lemma_has3(s: Seq<u32>, x: u32)
    requires
        s.len() == 3,
    ensures
        s.contains(x) <==> (x == s[0] || x == s[1] || x == s[2]),
{
    if x == s[0] {
        assert(s[0] == x);
    } else if x == s[1] {
        assert(s[1] == x);
    } else if x == s[2] {
        assert(s[2] == x);
    }
}

/// Below 256, two units have the same [`foldu_spec`] exactly where
/// Unicode caseless equality admits the first against the second, outside
/// Turkish casing and `CASELESS_RESTRICT`: the tables evaluated below 256
/// (`cg_pcre2_unicode::case::lemma_latin1_case`) put every unit's class
/// below 256 at itself and at most one other unit, its other case.
pub(crate) proof fn lemma_foldu_eq(c: u32, d: u32, opts: CaseOpts)
    requires
        c < 256,
        d < 256,
        !opts.turkish,
        !opts.restrict,
    ensures
        (foldu_spec(c as int) == foldu_spec(d as int)) == caseless_eq_spec(c, d, opts),
{
    cg_pcre2_unicode::case::lemma_latin1_case(d);
    if let Some(s) = cg_pcre2_unicode::case::spec_latin1_caseless_set(d) {
        lemma_has3(s, c);
    }
}

/// [`foldu_tab`] decides caseless equality below 256 ([`foldu_part`])
/// under any case options without Turkish casing or `CASELESS_RESTRICT`.
pub(crate) proof fn lemma_foldu_part(f: Seq<u8>, opts: CaseOpts)
    requires
        foldu_tab(f),
        !opts.turkish,
        !opts.restrict,
    ensures
        foldu_part(f, opts),
{
    reveal(foldu_tab);
    reveal(foldu_part);
    assert forall|c: int, d: int| 0 <= c < 256 && 0 <= d < 256 implies (#[trigger] f[c] == #[trigger] f[d])
        == caseless_eq_spec(c as u32, d as u32, opts) by {
        lemma_foldu_eq(c as u32, d as u32, opts);
        assert(f[c] as int == foldu_spec(c) && f[d] as int == foldu_spec(d));
    }
}

/// The fold table under UCP (`btvalidate::fold_of`'s arm): each unit's
/// least partner below 256 ([`foldu_spec`]), so it decides caseless
/// equality below 256 ([`foldu_part`], [`lemma_foldu_part`]) under every
/// case options [`foldu_opts`] admits. Proved, not checked: no pass over
/// the table runs where code is built.
pub(crate) fn foldu_of() -> (r: Vec<u8>)
    ensures
        r@.len() == 256,
        foldu_tab(r@),
        forall|opts: CaseOpts| !opts.turkish && !opts.restrict ==> #[trigger] foldu_part(r@, opts),
{
    let mut r: Vec<u8> = Vec::with_capacity(256);
    let mut c: u32 = 0;
    while c < 256
        invariant
            c <= 256,
            r@.len() == c,
            forall|u: int| 0 <= u < c ==> #[trigger] r@[u] as int == foldu_spec(u),
        decreases 256 - c,
    {
        let m = if c >= 0x61 && (c <= 0x7a || (c >= 0xe0 && c != 0xf7 && c != 0xff)) {
            c - 0x20
        } else {
            c
        };
        r.push(m as u8);
        c += 1;
    }
    proof {
        reveal(foldu_tab);
        assert forall|opts: CaseOpts| !opts.turkish && !opts.restrict implies #[trigger] foldu_part(r@, opts) by {
            lemma_foldu_part(r@, opts);
        }
    }
    r
}

/// `c` is one of `w`'s.
fn has_x(w: &Vec<u32>, c: u32) -> (r: bool)
    ensures
        r == w@.contains(c),
{
    let mut i: usize = 0;
    while i < w.len()
        invariant
            i <= w@.len(),
            forall|j: int| 0 <= j < i ==> w@[j] != c,
        decreases w@.len() - i,
    {
        if w[i] == c {
            return true;
        }
        i += 1;
    }
    false
}

/// [`foldu_opts`] and [`foldu_part`] of the table `f` (256 entries),
/// decided: for each group unit `d`, every unit of its class
/// (`btrefw::wclass`) below 256 has `d`'s entry, and every unit with
/// `d`'s entry is in its class (about 65k compares of bytes, and 256
/// classes). The tests' oracle ([`foldu_lay_x`]); the shipped path
/// relies on [`foldu_of`]'s proof instead ([`foldu_lay_e`]).
pub(crate) fn foldu_ok_x(p: &Program<u8>, f: &Vec<u8>) -> (r: bool)
    ensures
        r == (f@.len() == 256 && foldu_opts(*p) && foldu_part(f@, CaseOpts::spec_from_extra(p.extra_options))),
{
    if f.len() != 256 || p.extra_options & crate::options::EXTRA_TURKISH_CASING != 0 || p.extra_options
        & crate::options::EXTRA_CASELESS_RESTRICT != 0 {
        return false;
    }
    let ghost opts = CaseOpts::spec_from_extra(p.extra_options);
    assert(!opts.turkish && !opts.restrict);
    let mut d: usize = 0;
    while d < 256
        invariant
            d <= 256,
            f@.len() == 256,
            !opts.turkish,
            !opts.restrict,
            forall|c: int, e: int|
                #![trigger f@[c], f@[e]]
                0 <= c < 256 && 0 <= e < d ==> (f@[c] == f@[e]) == caseless_eq_spec(c as u32, e as u32, opts),
        decreases 256 - d,
    {
        let w = super::btrefw::wclass_x(d as u32);
        let fd = f[d];
        // The class's units below 256 have `d`'s entry.
        let mut j: usize = 0;
        while j < w.len()
            invariant
                d < 256,
                j <= w@.len(),
                w@ == wclass(d as u32),
                f@.len() == 256,
                fd == f@[d as int],
                !opts.turkish,
                !opts.restrict,
                forall|i: int| 0 <= i < j ==> (#[trigger] w@[i] < 256 ==> f@[w@[i] as int] == fd),
            decreases w@.len() - j,
        {
            let x = w[j];
            if x < 256 && f[x as usize] != fd {
                proof {
                    lemma_wclass(x, d as u32, opts);
                    assert(wclass(d as u32).contains(x)) by {
                        assert(wclass(d as u32)[j as int] == x);
                    }
                    assert((f@[x as int] == f@[d as int]) != caseless_eq_spec(x as int as u32, d as int as u32, opts));
                    reveal(foldu_part);
                }
                return false;
            }
            j += 1;
        }
        // Every unit with `d`'s entry is in the class.
        let mut c: usize = 0;
        while c < 256
            invariant
                d < 256,
                c <= 256,
                w@ == wclass(d as u32),
                f@.len() == 256,
                fd == f@[d as int],
                !opts.turkish,
                !opts.restrict,
                forall|i: int| 0 <= i < w@.len() ==> (#[trigger] w@[i] < 256 ==> f@[w@[i] as int] == fd),
                forall|x: int| 0 <= x < c ==> (#[trigger] f@[x] == fd) == wclass(d as u32).contains(x as u32),
            decreases 256 - c,
        {
            if f[c] == fd {
                if !has_x(&w, c as u32) {
                    proof {
                        lemma_wclass(c as u32, d as u32, opts);
                        assert((f@[c as int] == f@[d as int]) != caseless_eq_spec(c as int as u32, d as int as u32, opts));
                        reveal(foldu_part);
                    }
                    return false;
                }
            } else {
                proof {
                    if wclass(d as u32).contains(c as u32) {
                        let i = choose|i: int| 0 <= i < w@.len() && w@[i] == c as u32;
                        assert(w@[i] < 256 ==> f@[w@[i] as int] == fd);
                    }
                }
            }
            c += 1;
        }
        proof {
            assert forall|x: int, e: int| 0 <= x < 256 && 0 <= e < d + 1 implies (#[trigger] f@[x] == #[trigger] f@[e])
                == caseless_eq_spec(x as u32, e as u32, opts) by {
                if e == d {
                    lemma_wclass(x as u32, d as u32, opts);
                    assert(f@[x] == fd <==> wclass(d as u32).contains(x as u32));
                }
            }
        }
        d += 1;
    }
    proof {
        reveal(foldu_part);
    }
    true
}

/// [`foldu_lay`] of any layout `l`, its table checked ([`foldu_ok_x`]):
/// the tests' oracle path (`btvalidate::ref_inst_ok_x`, under
/// `btvalidate::layout_x`), which decides `btsim::inst_ok` of layouts
/// the tests' mutants change.
pub(crate) fn foldu_lay_x(p: &Program<u8>, l: &BtLayout) -> (r: bool)
    ensures
        r == foldu_lay(*p, l.lay()),
{
    p.ucp && !l.bail && foldu_ok_x(p, &l.fold)
}

/// [`foldu_lay`] of a layout whose table under UCP is [`foldu_of`]'s
/// ([`foldu_tab`], `btsim::fold_is`, from `btvalidate::layout_base`):
/// the shipped path (`btvalidate::inst_ok_core`). [`lemma_foldu_part`]
/// gives the table's half, so only the flags and options are read.
pub(crate) fn foldu_lay_e(p: &Program<u8>, l: &BtLayout) -> (r: bool)
    requires
        p.ucp ==> foldu_tab(l.fold@),
    ensures
        r == foldu_lay(*p, l.lay()),
{
    let r = p.ucp && !l.bail && l.fold.len() == 256 && p.extra_options & crate::options::EXTRA_TURKISH_CASING == 0
        && p.extra_options & crate::options::EXTRA_CASELESS_RESTRICT == 0;
    proof {
        if r {
            let opts = CaseOpts::spec_from_extra(p.extra_options);
            assert(!opts.turkish && !opts.restrict);
            lemma_foldu_part(l.fold@, opts);
        }
    }
    r
}

// ---- The bridge ----

/// Over a table that decides caseless equality ([`foldu_part`]), the
/// state model's walk outside UTF mode (`spec::refu_walk(false, ..)`:
/// one unit a character, compared by `caseless_eq_spec`) of the group's
/// units `b..e` of `s` against `s` from `pos` is the unit loop's compare
/// through the table (`btrefi::refi_text`): on past all of them, or no
/// match.
pub(crate) proof fn lemma_walk_fold(f: Seq<u8>, s: Seq<u8>, b: int, e: int, pos: int, opts: CaseOpts)
    requires
        0 <= b <= e <= s.len(),
        0 <= pos <= s.len(),
        f.len() == 256,
        foldu_part(f, opts),
    ensures
        refu_walk(false, s, s, b, e, pos, opts) == if refi_text(s, f, pos, b, e) {
            Some(pos + (e - b))
        } else {
            None
        },
    decreases e - b,
{
    reveal(foldu_part);
    reveal(refu_walk);
    reveal(char_at_spec);
    if b < e {
        let d = s[b] as u32;
        assert(char_at_spec(s, false, b) == Some((d, 1int)));
        if pos < s.len() {
            lemma_walk_fold(f, s, b + 1, e, pos + 1, opts);
            let c = s[pos] as u32;
            assert(char_at_spec(s, false, pos) == Some((c, 1int)));
            assert((f[s[pos] as int] == f[s[b] as int]) == caseless_eq_spec(c, d, opts));
            if refi_text(s, f, pos, b, e) {
                assert(f[s[pos + 0] as int] == f[s[b + 0] as int]);
                assert forall|i: int| 0 <= i < e - (b + 1) implies #[trigger] f[s[(pos + 1) + i] as int] == f[s[(b + 1) + i] as int] by {
                    assert(f[s[pos + (i + 1)] as int] == f[s[b + (i + 1)] as int]);
                    assert(pos + (i + 1) == (pos + 1) + i && b + (i + 1) == (b + 1) + i);
                }
                assert(refi_text(s, f, pos + 1, b + 1, e));
            }
            if f[s[pos] as int] == f[s[b] as int] && refi_text(s, f, pos + 1, b + 1, e) {
                assert forall|i: int| 0 <= i < e - b implies #[trigger] f[s[pos + i] as int] == f[s[b + i] as int] by {
                    if i > 0 {
                        assert(f[s[(pos + 1) + (i - 1)] as int] == f[s[(b + 1) + (i - 1)] as int]);
                        assert((pos + 1) + (i - 1) == pos + i && (b + 1) + (i - 1) == b + i);
                    }
                }
                assert(refi_text(s, f, pos, b, e));
            }
        } else {
            assert(char_at_spec(s, false, pos) is None);
        }
    }
}

/// A caseless backreference's step outside UTF mode, the window the
/// whole subject (`spec::ref_end_k`): with the tables' lower-case map
/// as the fold table outside UCP (`btsim::fold_ok`, through
/// `btrefi::lemma_refi_literal`), and with a table [`foldu_lay`] holds
/// of under it ([`lemma_walk_fold`]), a set span inside the window
/// matches exactly where the unit loop's compare (`btrefi::refi_text`)
/// holds, on past the span; anything else is as `spec::ref_end_k` says
/// of an unset span or one outside the window.
pub(crate) proof fn lemma_refk_text(p: Program<u8>, l: BtLay, v: AttemptView<u8>, cfg: Config, g: int)
    requires
        !p.utf,
        v.whole == v.s,
        fold_ok(p, l) || foldu_lay(p, l),
        0 <= cfg.pos <= v.s.len(),
    ensures
        ref_end_k(p, v, cfg, g, true) == match ref_span_c(cfg.slots, g) {
            None => if p.compile_options & crate::options::MATCH_UNSET_BACKREF != 0 {
                Some(cfg.pos)
            } else {
                None
            },
            Some((b, e)) => if 0 <= b <= e <= v.s.len() && refi_text(v.s, l.fold, cfg.pos, b, e) {
                Some(cfg.pos + (e - b))
            } else {
                None
            },
        },
{
    if let Some((b, e)) = ref_span_c(cfg.slots, g) {
        if 0 <= b <= e <= v.s.len() {
            if p.ucp {
                lemma_walk_fold(l.fold, v.s, b, e, cfg.pos, CaseOpts::spec_from_extra(p.extra_options));
            } else {
                lemma_refi_literal(p.tables@, l.fold, v.s, cfg.pos, b, e);
            }
        }
    }
}

} // verus!
