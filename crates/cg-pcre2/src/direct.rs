//! Direct emit: a pattern straight to its VM program, with no AST and no
//! IR, for the patterns it takes; `None` for the rest, which compile the
//! usual way. Its program, and the facts the fast tier reads beside it,
//! are the ones `compile(possess(lower(parse(p))))` gives, proved
//! (verus/theorems/DE1.md).
//!
//! It takes a sequence of pieces, each an item repeated by `*`, `+` or
//! `?` of any greed or not: a plain literal character, `.`, or a class of
//! class characters (`cls_char`) and ranges of them, positive or negated, not one
//! character alone, a positive pair of case partners (`[aA]`, but for `K`,
//! `S` and `I`) tested in place (`cg_pcre2_syntax::subset`), in the 8-bit
//! library. Under `CASELESS`
//! (outside UCP), or after a leading `(?i)`, it takes no class, and each
//! character is matched caselessly (upstream's `OP_CHARI`). It makes
//! the repeats possessive that
//! auto-possessification would, and grows a construct at a time, each
//! with its proof. [`read_pieces`] declines a pattern at its first `|`,
//! `(` or `)`; a pattern of alternatives and groups is the grouped emit's
//! ([`grp`], DE1 item 22), which composes the stage proofs for such
//! patterns (items 11, 12 and 15 to 17, 21) and is proved to give the IR
//! path's program (`engine::grouped_emit_is_the_full_compile`).

#[cfg(verus_keep_ghost)]
use crate::analysis::study::bits::{el_desc, smap, sopt, sq_items, tfail, tset};
use crate::analysis::study::bits::{or_bits, pair_none, zero_bits};
#[cfg(verus_keep_ghost)]
use crate::analysis::study::{bitmap_is, holds};
use crate::compile::subset::SEQ_MAX;
#[cfg(verus_keep_ghost)]
use crate::compile::subset::{
    all_pieces, bare, bit_set, bsr_of, class_sets, class_values, kind_chars, lemma_pseq_code,
    lemma_run_len, lemma_run_len_exact, lit_at, lit_values, long_at, op_mark, piece_inst,
    plain_class, plain_classes, run_len, seg_next, seq_classes, seq_code, seq_lits, seq_prog,
    tok_classes, tok_code, tok_item, tok_piece, unit_values, values_of,
};
use crate::compile::try_push;
use crate::driver::Lead;
use crate::driver::{LEAD_CHUNKS, LEAD_MAX};
use crate::options::{
    CG_PCRE2_EXTRA_NO_LINEAR, CompileOptions, NO_AUTO_POSSESS, NO_START_OPTIMIZE,
    OPTIM_AUTO_POSSESS, OPTIM_START_OPTIMIZE, UCP, UTF,
};
use crate::tables::Tables;
#[cfg(verus_keep_ghost)]
use crate::vm::verify::{
    Open, inst_ok, lemma_balanced_intro, open_after, pos_regs_fit, step_open, wf,
};
use crate::vm::{Bsr, Class, CodeUnit, InPlace, Inst, Newline, Program, RepeatMode};
use cg_pcre2_syntax::Width;
#[cfg(verus_keep_ghost)]
use cg_pcre2_syntax::ast::ClassItem;
use cg_pcre2_syntax::ast::Greed;
use cg_pcre2_syntax::parse::{opt, xopt};
#[cfg(verus_keep_ghost)]
use cg_pcre2_syntax::subset::GTok;
use cg_pcre2_syntax::subset::{POSSESS_MAX, Tok};
#[cfg(verus_keep_ghost)]
use cg_pcre2_syntax::subset::{
    apart, ascii_flip, atom_item, atom_len, case_ok, case_partners, char_tok, chosen_at, class_has,
    cls_at, cls_char, cls_from, cls_items, cls_members, cls_neg, cls_range, cls_run, dig_at,
    dig_set, dot_kind, esc_at, esc_unit, esc_val, gitem_at, good_item, hex_at, hex_digits, hex_of,
    item_at, item_has, lemma_class_has_step, lemma_cls_run, lemma_pair_negated, lemma_pair_two,
    lemma_pat_rtoks_len, lemma_possessed_frame, lemma_rep_tok, lemma_walk_dot, letter, no_class,
    no_dig, not_at, not_mark, not_set, odd_case, opt_pre, pair_of, pair_set, pat_greed, pat_otoks,
    pat_rtok, pat_rtoks, pat_tok, piece_len, plain, possessed, pre_len, pre_opts, quant_at,
    quant_max, quant_min, quant_unit, rep_greed, rep_tok, rseq_from, rseq_pattern, seq_checks,
    seq_options, seq_unit, suffix_at, tok_char, tok_has, tok_len, tok_of, tok_set, toks_rep,
    type_mark, walk_from,
};
use vstd::prelude::*;

/// The parts of the grouped direct emit that do not depend on its code
/// layout, proved.
pub(crate) mod grp_common;

/// The code layout of the grouped direct emit, design A: its code after
/// each element read, and its insertions (specifications and proofs).
#[cfg(verus_keep_ghost)]
mod grp_layout;

/// The grouped direct emit's program is well formed (a proof).
#[cfg(verus_keep_ghost)]
pub(crate) mod grp_wf;

/// The grouped direct emit, design A (insert and relocate).
pub(crate) mod grp;

/// The grouped direct emit's possessive mask, read off its program at
/// tier-up.
pub(crate) mod grp_mask;

verus! {

/// What the direct emit makes of a sequence of items `ts` under
/// `options`, with `tables`: the sequence's code, literals and classes,
/// no registers or other side tables, and the settings the IR path copies
/// from the options.
pub(crate) open spec fn direct_program<U: CodeUnit>(p: &Program<U>, ts: Seq<Tok>, options: &CompileOptions, tables: Tables) -> bool {
    &&& p.insts@ == seq_prog(ts)
    &&& lit_values(p) == seq_lits(ts, 0)
    &&& class_values(p) == seq_classes(ts, 0)
    &&& plain_classes(p)
    &&& bare(p)
    &&& p.captures == 0
    &&& p.names@.len() == 0
    &&& p.utf == (options.options & UTF != 0)
    &&& p.ucp == (options.options & UCP != 0)
    &&& p.newline as u32 == options.newline
    &&& p.bsr == bsr_of(options.bsr)
    &&& p.compile_options == options.options
    &&& p.extra_options == options.extra_options & !CG_PCRE2_EXTRA_NO_LINEAR
    &&& p.tables@ == tables@
}

/// The pieces of `ts` before item `t` are emitted: `insts`, `literals`
/// and `classes` are what they compile to, and what the pieces from `t`
/// on compile to completes them.
pub(crate) open spec fn emitted<U: CodeUnit>(
    insts: Seq<Inst>,
    literals: Seq<Vec<U>>,
    classes: Seq<Class>,
    ts: Seq<Tok>,
    t: int,
) -> bool {
    &&& 0 <= t <= ts.len()
    &&& literals.len() <= t
    &&& classes.len() <= t
    &&& insts + seq_code(ts, t, literals.len() as int, classes.len() as int) == seq_code(ts, 0, 0, 0)
    &&& values_of(literals) + seq_lits(ts, t) == seq_lits(ts, 0)
    &&& class_sets(classes) + seq_classes(ts, t) == seq_classes(ts, 0)
    &&& forall|k: int| 0 <= k < classes.len() ==> plain_class(#[trigger] classes[k])
}

/// A run of two or more literal characters from `t` to `e`, emitted as
/// one `Literal` of `run`, the literal table's next entry.
proof fn lemma_emit_run<U: CodeUnit>(
    insts: Seq<Inst>,
    literals: Seq<Vec<U>>,
    classes: Seq<Class>,
    ts: Seq<Tok>,
    t: int,
    e: int,
    run: Vec<U>,
)
    requires
        emitted(insts, literals, classes, ts, t),
        long_at(ts, t),
        seg_next(ts, t) == e,
        unit_values(run@) == kind_chars(ts, t, e),
    ensures
        emitted(insts.push(Inst::Literal(literals.len() as u32)), literals.push(run), classes, ts, e),
{
    let l = literals.len() as int;
    let nc = classes.len() as int;
    assert(seq_code(ts, t, l, nc) == seq![Inst::Literal(l as u32)] + seq_code(ts, e, l + 1, nc));
    assert(insts.push(Inst::Literal(l as u32)) + seq_code(ts, e, l + 1, nc) =~= insts + seq_code(ts, t, l, nc));
    assert(seq_lits(ts, t) == seq![kind_chars(ts, t, e)] + seq_lits(ts, e));
    assert(values_of(literals.push(run)) =~= values_of(literals).push(kind_chars(ts, t, e)));
    assert(values_of(literals.push(run)) + seq_lits(ts, e) =~= values_of(literals) + seq_lits(ts, t));
    assert(seq_classes(ts, t) == seq_classes(ts, e));
    assert(e - t >= 2);
}

/// A plain character's item: one code unit, its character.
proof fn lemma_plain_tok<U: CodeUnit>(p: Seq<U>, i: int, c: u32)
    requires
        0 <= i < p.len(),
        p[i].spec_value() <= 0x7f,
        plain(p[i].spec_value() as u8),
    ensures
        !cls_at(p, i),
        tok_len(p, i) == 1,
        pat_tok(p, i, c) == char_tok(p[i].spec_value(), c),
        item_at(p, i),
{
}

/// `v` with its case flipped by the default tables ([`ascii_flip`]).
// Comparisons, not `RangeInclusive::contains`: vstd states it only through `contains_spec`.
#[allow(clippy::manual_range_contains)]
fn flip(v: u32) -> (r: u32)
    ensures
        r == ascii_flip(v),
{
    if 0x61 <= v && v <= 0x7a {
        v - 0x20
    } else if 0x41 <= v && v <= 0x5a {
        v + 0x20
    } else {
        v
    }
}

/// Is `v` a plain character ([`plain`])?
// Comparisons, not `RangeInclusive::contains`, which Verus does not
// specify; `as u8` once `v` is below 0x80.
#[allow(clippy::manual_range_contains, clippy::cast_possible_truncation)]
fn is_plain(v: u32) -> (r: bool)
    ensures
        r == (v <= 0x7f && plain(v as u8)),
{
    if v > 0x7f {
        return false;
    }
    let b = v as u8;
    0x20 <= b && b <= 0x7f && !matches!(
        b,
        b'\\' | b'^' | b'$' | b'.' | b'[' | b']' | b'|' | b'(' | b')' | b'?' | b'*' | b'+' | b'{' | b'}'
    )
}

/// Can `v` start an item of a sequence: a plain character, `.` or a
/// class's `[`? A unit that cannot is no piece's first.
fn starts_item(v: u32) -> bool {
    is_plain(v) || v == 0x2e || v == 0x5b
}

/// Is `v` a character a `\` makes itself ([`esc_unit`])?
// Comparisons, not `RangeInclusive::contains`: vstd states it only through `contains_spec`.
#[allow(clippy::manual_range_contains)]
fn is_esc_unit(v: u32) -> (r: bool)
    ensures
        r == esc_unit(v),
{
    0x20 <= v && v <= 0x7f && !(0x30 <= v && v <= 0x39) && !(0x41 <= v && v <= 0x5a) && !(0x61 <= v && v <= 0x7a)
}

/// The character of the hex digits `a` and `b` ([`hex_digits`]), when
/// it is an [`esc_unit`].
// Comparisons, not `RangeInclusive::contains`: vstd states it only through `contains_spec`.
#[allow(clippy::manual_range_contains)]
fn hex_esc(a: u32, b: u32) -> (r: Option<u32>)
    ensures
        r is Some <==> hex_digits(a, b),
        r matches Some(v) ==> v == (hex_of(a) * 16 + hex_of(b)) as u32 && esc_unit(v),
{
    proof {
        reveal(hex_digits);
    }
    let h = if 0x30 <= a && a <= 0x39 {
        a - 0x30
    } else if 0x41 <= a && a <= 0x46 {
        a - 0x41 + 10
    } else if 0x61 <= a && a <= 0x66 {
        a - 0x61 + 10
    } else {
        return None;
    };
    let l = if 0x30 <= b && b <= 0x39 {
        b - 0x30
    } else if 0x41 <= b && b <= 0x46 {
        b - 0x41 + 10
    } else if 0x61 <= b && b <= 0x66 {
        b - 0x61 + 10
    } else {
        return None;
    };
    let v = h * 16 + l;
    if is_esc_unit(v) {
        Some(v)
    } else {
        None
    }
}

/// The hex escape at `j` ([`hex_at`]), its character, if one is there.
fn read_hex<U: CodeUnit>(pattern: &[U], j: usize) -> (r: Option<u32>)
    requires
        j < pattern@.len(),
    ensures
        r is Some <==> hex_at(pattern@, j as int),
        r matches Some(ch) ==> ch == esc_val(pattern@, j as int) && esc_unit(ch) && ch <= 0x7f && esc_at(
            pattern@,
            j as int,
        ),
{
    if pattern.len() - j > 3 && pattern[j].value() == 0x5c && pattern[j + 1].value() == 0x78 {
        hex_esc(pattern[j + 2].value(), pattern[j + 3].value())
    } else {
        None
    }
}

/// Is `v` a class item's character ([`cls_char`])?
// Comparisons, not `RangeInclusive::contains`: vstd states it only through `contains_spec`.
#[allow(clippy::manual_range_contains)]
fn is_cls_char(v: u32) -> (r: bool)
    ensures
        r == cls_char(v),
{
    proof {
        reveal(cg_pcre2_syntax::subset::cls_meta);
    }
    0x21 <= v && v <= 0x7e && v != 0x5c && v != 0x5b && v != 0x5d && v != 0x2d && v != 0x5e && v != 0x3a && v != 0x2e
        && v != 0x3d
}

/// Are `a` and `b` ASCII case partners ([`case_partners`])?
// Comparisons, not `RangeInclusive::contains`: vstd states it only through `contains_spec`.
#[allow(clippy::manual_range_contains)]
fn is_case_partners(a: u32, b: u32) -> (r: bool)
    ensures
        r == case_partners(a, b),
{
    (0x41 <= a && a <= 0x5a && b == a + 0x20) || (0x61 <= a && a <= 0x7a && b == a - 0x20)
}

/// Is `a` an [`odd_case`] letter: `K`, `k`, `S`, `s`, `I` or `i`?
fn is_odd_case(a: u32) -> (r: bool)
    ensures
        r == odd_case(a),
{
    a == 0x4b || a == 0x6b || a == 0x53 || a == 0x73 || a == 0x49 || a == 0x69
}

/// Two bytes that differ differ in a bit.
proof fn lemma_byte_diff(x: u8, y: u8) -> (k: u32)
    requires
        x != y,
    ensures
        k < 8,
        ((x & (1u8 << k)) != 0) != ((y & (1u8 << k)) != 0),
{
    assert(((x & (1u8 << 0u32)) != 0) != ((y & (1u8 << 0u32)) != 0) || ((x & (1u8 << 1u32)) != 0) != ((y & (1u8 << 1u32)) != 0)
        || ((x & (1u8 << 2u32)) != 0) != ((y & (1u8 << 2u32)) != 0) || ((x & (1u8 << 3u32)) != 0) != ((y & (1u8 << 3u32)) != 0)
        || ((x & (1u8 << 4u32)) != 0) != ((y & (1u8 << 4u32)) != 0) || ((x & (1u8 << 5u32)) != 0) != ((y & (1u8 << 5u32)) != 0)
        || ((x & (1u8 << 6u32)) != 0) != ((y & (1u8 << 6u32)) != 0) || ((x & (1u8 << 7u32)) != 0) != ((y & (1u8 << 7u32)) != 0))
        by (bit_vector)
        requires
            x != y,
    ;
    if ((x & (1u8 << 0u32)) != 0) != ((y & (1u8 << 0u32)) != 0) {
        0
    } else if ((x & (1u8 << 1u32)) != 0) != ((y & (1u8 << 1u32)) != 0) {
        1
    } else if ((x & (1u8 << 2u32)) != 0) != ((y & (1u8 << 2u32)) != 0) {
        2
    } else if ((x & (1u8 << 3u32)) != 0) != ((y & (1u8 << 3u32)) != 0) {
        3
    } else if ((x & (1u8 << 4u32)) != 0) != ((y & (1u8 << 4u32)) != 0) {
        4
    } else if ((x & (1u8 << 5u32)) != 0) != ((y & (1u8 << 5u32)) != 0) {
        5
    } else if ((x & (1u8 << 6u32)) != 0) != ((y & (1u8 << 6u32)) != 0) {
        6
    } else {
        7
    }
}

/// A case pair's characters, a letter `A` to `Z` and its lower case, are
/// in bytes 8 to 11 and 12 to 15 of their bitmap, the lower four bytes
/// on: a bitmap with a bit outside them, or whose two halves differ, is
/// none ([`pair_set`]).
// Comparisons, not `RangeInclusive::contains`: vstd states it only through `contains_spec`.
#[allow(clippy::manual_range_contains)]
fn pair_shape(bits: &[u8; 32]) -> (r: bool)
    ensures
        pair_set(ISet::new(|x: u32| bit_set(*bits, x))) ==> r,
{
    broadcast use vstd::iset::lemma_iset_new;
    broadcast use vstd::array::group_array_axioms;

    let ghost s = ISet::new(|x: u32| bit_set(*bits, x));
    let mut k: usize = 0;
    while k < 32
        invariant
            k <= 32,
            s == ISet::new(|x: u32| bit_set(*bits, x)),
        decreases 32 - k,
    {
        if (k < 8 || k >= 16) && bits[k] != 0 {
            proof {
                if pair_set(s) {
                    let a = choose|a: u32| letter(a) && !odd_case(a) && #[trigger] pair_of(a) == s;
                    let m = lemma_byte_some_bit(bits[k as int]);
                    let x = ((k as u32) << 3) | m;
                    lemma_char_bit(0, k as u32, m);
                    assert(bit_set(*bits, x));
                    assert(s.contains(x));
                    assert(pair_of(a).contains(x));
                    assert(letter(x));
                    assert(x >> 3 == k as u32);
                    assert(0x41 <= x <= 0x7a ==> 8 <= (x >> 3) < 16) by (bit_vector);
                }
            }
            return false;
        }
        if 8 <= k && k < 12 && bits[k] != bits[k + 4] {
            proof {
                if pair_set(s) {
                    let a = choose|a: u32| letter(a) && !odd_case(a) && #[trigger] pair_of(a) == s;
                    let m = lemma_byte_diff(bits[k as int], bits[k + 4]);
                    let x = ((k as u32) << 3) | m;
                    let y = (((k + 4) as u32) << 3) | m;
                    lemma_char_bit(0, k as u32, m);
                    lemma_char_bit(0, (k + 4) as u32, m);
                    assert(8 <= k < 12 && m < 8 ==> y == x + 0x20 && 0x40 <= x < 0x60) by (bit_vector)
                        requires
                            x == ((k as u32) << 3) | m,
                            y == (((k + 4) as u32) << 3) | m,
                    ;
                    // A character of the pair in the upper half has its
                    // lower case in the lower half, and back.
                    if bit_set(*bits, x) {
                        assert(pair_of(a).contains(x));
                        assert(0x41 <= x <= 0x5a);
                        assert(pair_of(a).contains(ascii_flip(x)));
                        assert(bit_set(*bits, y));
                    } else {
                        assert(bit_set(*bits, y));
                        assert(pair_of(a).contains(y));
                        assert(pair_of(a).contains(ascii_flip(y)));
                        assert(bit_set(*bits, x));
                    }
                }
            }
            return false;
        }
        k += 1;
    }
    true
}

/// Whether the characters of the bitmap `bits` are a case pair's
/// ([`pair_set`]): an upper-case letter that is no [`odd_case`] one and
/// its lower case, and nothing else.
fn pair_bits(bits: &[u8; 32]) -> (r: bool)
    ensures
        r == pair_set(ISet::new(|x: u32| bit_set(*bits, x))),
{
    broadcast use vstd::iset::lemma_iset_new;
    broadcast use vstd::array::group_array_axioms;

    let ghost s = ISet::new(|x: u32| bit_set(*bits, x));
    // Most classes fail on their bytes alone, before the 26 letters.
    if !pair_shape(bits) {
        return false;
    }
    let mut a: u32 = 0x41;
    while a <= 0x5a
        invariant
            0x41 <= a <= 0x5b,
            s == ISet::new(|x: u32| bit_set(*bits, x)),
            forall|u: u32| 0x41 <= u < a && !odd_case(u) ==> #[trigger] pair_of(u) != s,
        decreases 0x5b - a,
    {
        if !is_odd_case(a) {
            let mut m = [0u8; 32];
            proof {
                assert forall|x: u32| !(#[trigger] bit_set(m, x)) by {
                    if x < 256 {
                        lemma_char_bit(x, 0, 0);
                        assert(m[(x >> 3) as int] == 0u8);
                        lemma_byte_bits(0, 0, x & 7);
                    }
                }
            }
            crate::compile::set_bits(&mut m, a, a);
            crate::compile::set_bits(&mut m, a + 0x20, a + 0x20);
            let mut same = true;
            let mut k: usize = 0;
            while k < 32
                invariant
                    k <= 32,
                    same == forall|b: int| 0 <= b < k ==> #[trigger] m[b] == bits[b],
                decreases 32 - k,
            {
                if m[k] != bits[k] {
                    same = false;
                }
                k += 1;
            }
            proof {
                assert(pair_of(a) =~= ISet::new(|x: u32| bit_set(m, x)));
                if same {
                    assert(m =~= *bits);
                } else if pair_of(a) == s {
                    assert forall|c: u32| c < 256 implies (#[trigger] bit_set(m, c) <==> bit_set(*bits, c)) by {
                        assert(pair_of(a).contains(c) == s.contains(c));
                    }
                    crate::compile::subset::lemma_bits_eq(m, *bits);
                }
            }
            if same {
                proof {
                    assert(letter(a) && !odd_case(a) && pair_of(a) == s);
                }
                return true;
            }
        }
        a += 1;
    }
    proof {
        if pair_set(s) {
            let u = choose|u: u32| letter(u) && !odd_case(u) && #[trigger] pair_of(u) == s;
            if 0x61 <= u <= 0x7a {
                let w = (u - 0x20) as u32;
                assert(pair_of(w) =~= pair_of(u));
                assert(!odd_case(w));
            }
        }
    }
    false
}

/// The options under which a sequence of items stays one
/// ([`seq_options`]), tested a bit at a time.
fn takes_options(options: &CompileOptions) -> (r: bool)
    ensures
        r == seq_options(options.options, options.extra_options & !CG_PCRE2_EXTRA_NO_LINEAR),
{
    let o = options.options;
    let x = options.extra_options & !CG_PCRE2_EXTRA_NO_LINEAR;
    o & opt::UTF == 0 && o & opt::MATCH_INVALID_UTF == 0 && o & opt::EXTENDED == 0 && o & opt::EXTENDED_MORE == 0
        && o & opt::AUTO_CALLOUT == 0 && o & opt::LITERAL == 0 && (o & opt::CASELESS == 0 || o & opt::UCP == 0) && o
        & opt::ALT_EXTENDED_CLASS == 0 && x & xopt::MATCH_LINE == 0 && x & xopt::MATCH_WORD == 0
}

/// The IR path's own refusals the direct emit leaves to it ([`seq_checks`]
/// fails): an option bit that is not public, `UCP` with `NEVER_UCP`,
/// Turkish casing (which needs UTF in the 8-bit library); the length and
/// the newline convention are checked where they are read.
fn passes_checks(options: &CompileOptions) -> (r: bool)
    ensures
        r == (options.options & !opt::PUBLIC == 0 && options.extra_options & !CG_PCRE2_EXTRA_NO_LINEAR & !xopt::PUBLIC == 0
            && !(options.options & UCP != 0 && options.options & opt::NEVER_UCP != 0)
            && options.extra_options & !CG_PCRE2_EXTRA_NO_LINEAR & xopt::TURKISH_CASING == 0),
{
    let o = options.options;
    let x = options.extra_options & !CG_PCRE2_EXTRA_NO_LINEAR;
    o & !opt::PUBLIC == 0 && x & !xopt::PUBLIC == 0 && !(o & UCP != 0 && o & opt::NEVER_UCP != 0) && x
        & xopt::TURKISH_CASING == 0
}

/// The atoms of a class item from `from` on ([`cls_run`]): where they
/// end, and the bitmap of their characters ([`cls_items`]).
fn cls_scan<U: CodeUnit>(pattern: &[U], from: usize) -> (r: (usize, [u8; 32]))
    requires
        from <= pattern@.len(),
    ensures
        r.0 == from + cls_run(pattern@, from as int),
        from <= r.0 <= pattern@.len(),
        forall|c: u32| #[trigger] bit_set(r.1, c) <==> class_has(
            cls_items(pattern@, from as int),
            cls_items(pattern@, from as int).len() as int,
            c as int,
        ),
{
    let ghost p = pattern@;
    let mut bits = [0u8; 32];
    let ghost mut done: Seq<ClassItem> = Seq::empty();
    proof {
        broadcast use vstd::array::group_array_axioms;
        assert forall|c: u32| !(#[trigger] bit_set(bits, c)) by {
            if c < 256 {
                assert((c >> 3u32) < 32u32) by (bit_vector)
                    requires
                        c < 256u32;
                assert(bits[(c >> 3) as int] == 0u8);
                assert((0u8 & (1u8 << (c & 7u32))) == 0u8) by (bit_vector);
            }
        }
        assert(done + cls_items(p, from as int) =~= cls_items(p, from as int));
    }
    let mut k = from;
    while k < pattern.len() && is_cls_char(pattern[k].value())
        invariant
            p == pattern@,
            from <= k <= p.len(),
            done + cls_items(p, k as int) == cls_items(p, from as int),
            k + cls_run(p, k as int) == from + cls_run(p, from as int),
            forall|j: int| 0 <= j < done.len() ==> good_item(#[trigger] done[j]),
            forall|c: u32| #[trigger] bit_set(bits, c) <==> class_has(done, done.len() as int, c as int),
        decreases p.len() - k,
    {
        let lo = pattern[k].value();
        let range = pattern.len() - k > 2 && pattern[k + 1].value() == 0x2d && is_cls_char(pattern[k + 2].value())
            && lo < pattern[k + 2].value();
        let hi = if range {
            pattern[k + 2].value()
        } else {
            lo
        };
        let ghost b0 = bits;
        crate::compile::set_bits(&mut bits, lo, hi);
        let step = if range {
            3
        } else {
            1
        };
        proof {
            let it = atom_item(p, k as int);
            let next = k + atom_len(p, k as int);
            assert(range == cls_range(p, k as int));
            assert(next == k + step);
            assert(cls_items(p, k as int) == seq![it] + cls_items(p, next));
            let done2 = done.push(it);
            assert(done2 + cls_items(p, next) =~= done + cls_items(p, k as int));
            assert(good_item(it));
            assert forall|j: int| 0 <= j < done2.len() implies good_item(#[trigger] done2[j]) by {
                if j < done.len() {
                    assert(done2[j] == done[j]);
                }
            }
            assert forall|c: u32| #[trigger] bit_set(bits, c) <==> class_has(done2, done2.len() as int, c as int) by {
                lemma_class_has_step(done2, done.len() as int, c as int);
                assert(done2.subrange(0, done.len() as int) =~= done);
                assert(class_has(done2, done.len() as int, c as int) == class_has(done, done.len() as int, c as int)) by {
                    if class_has(done2, done.len() as int, c as int) {
                        let j = choose|j: int| 0 <= j < done.len() && #[trigger] item_has(done2[j], c as int);
                        assert(done2[j] == done[j]);
                    }
                    if class_has(done, done.len() as int, c as int) {
                        let j = choose|j: int| 0 <= j < done.len() && #[trigger] item_has(done[j], c as int);
                        assert(done2[j] == done[j]);
                    }
                }
                if c >= 256 {
                    if class_has(done2, done2.len() as int, c as int) {
                        let j = choose|j: int| 0 <= j < done2.len() && #[trigger] item_has(done2[j], c as int);
                        assert(good_item(done2[j]));
                    }
                }
            }
            done = done2;
        }
        k += step;
    }
    proof {
        lemma_cls_run(p, k as int);
        assert(done =~= cls_items(p, from as int));
    }
    (k, bits)
}

/// The code units `from..to` of the pattern, as a literal; `None` when it
/// cannot be allocated.
// One copy into the reserved room rather than a push per unit: inlined
// into `engine::compile`, a per-unit loop reloads the pattern pointer and
// the vector's length from the stack on every unit.
fn units<U: CodeUnit>(pattern: &[U], from: usize, to: usize) -> (r: Option<Vec<U>>)
    requires
        from <= to <= pattern@.len(),
    ensures
        r matches Some(run) ==> run@ == pattern@.subrange(from as int, to as int),
{
    let mut run: Vec<U> = Vec::new();
    if crate::budget::try_reserve_exact(&mut run, to - from).is_err() {
        return None;
    }
    crate::budget::extend_within(&mut run, vstd::slice::slice_subrange(pattern, from, to));
    proof {
        assert(run@ =~= pattern@.subrange(from as int, to as int));
    }
    Some(run)
}

// ---- Reading pieces ----

/// An item as the direct emit reads it: a character (`kind` 0, `ch`),
/// `.` (1), or a class (2) of the bitmap `bits`, `negated` or not, a case
/// pair's (`pair`, tested in place) or not; `end`
/// is where it ends.
struct Item {
    kind: u8,
    ch: u32,
    bits: [u8; 32],
    negated: bool,
    pair: bool,
    /// `\d`: a class of the digits tested in place in a repeat's minimum
    /// (upstream's `OP_DIGIT`).
    digit: bool,
    /// A negated class of one character, `[^c]` (upstream's `OP_NOT`).
    one: bool,
    end: usize,
}

/// A piece as the direct emit reads it: its item, then its quantifier and
/// greed suffix (each 0 for none); `next` is where it ends.
struct Piece {
    item: Item,
    quant: u32,
    suffix: u32,
    next: usize,
}

/// The characters a class item read holds: its bitmap's, or for a
/// negated one every other; `\d` holds the type mark too, and `[^c]`
/// lacks the not mark ([`cg_pcre2_syntax::subset::not_set`]).
spec fn it_set(it: Item) -> ISet<u32> {
    ISet::new(|x: u32| ((bit_set(it.bits, x) != it.negated) || (it.digit && x == type_mark())) && !(it.one && x == not_mark()))
}

/// The [`Tok`] of an item read, under the compile options `c`.
spec fn it_tok(it: Item, c: u32) -> Tok {
    if it.kind == 0 {
        char_tok(it.ch, c)
    } else if it.kind == 1 {
        tok_of(dot_kind(c))
    } else {
        Tok::Class(it_set(it))
    }
}

/// The greed a suffix writes: `?` lazy, `+` possessive, none greedy.
spec fn suffix_greed(s: u32) -> Greed {
    if s == 0x3f {
        Greed::Lazy
    } else if s == 0x2b {
        Greed::Possessive
    } else {
        Greed::Greedy
    }
}

/// The [`Tok`] of a piece read, under the compile options `c`.
spec fn pc_tok(pc: Piece, c: u32) -> Tok {
    if pc.quant != 0 {
        Tok::Rep(
            Box::new(rep_tok(it_tok(pc.item, c), c)),
            quant_min(pc.quant),
            quant_max(pc.quant),
            rep_greed(suffix_greed(pc.suffix), c),
        )
    } else {
        it_tok(pc.item, c)
    }
}

/// `pc` is the piece at `j` of `p` as [`pat_rtok`] reads it, under the
/// compile options `c`. A character is the item's last code unit: a
/// [`plain`] one, or the one a `\` escapes.
spec fn read_ok<U: CodeUnit>(p: Seq<U>, j: int, pc: Piece, c: u32) -> bool {
    &&& gitem_at(p, j)
    &&& pc.item.kind <= 2
    &&& pc.item.kind == 0 ==> pc.item.ch <= 0x7f && pc.item.ch == (if esc_at(p, j) {
        esc_val(p, j)
    } else {
        p[j].spec_value()
    })
    &&& pc.item.kind == 0 && item_at(p, j) ==> pc.item.ch == p[j].spec_value() && plain(pc.item.ch as u8)
    &&& pc.item.kind == 1 ==> p[j].spec_value() == 0x2e
    &&& pc.item.kind == 2 ==> (cls_at(p, j) && !pc.item.digit && !pc.item.one) || (dig_at(p, j) && pc.item.digit && !pc.item.one) || (
    not_at(p, j) && pc.item.one && !pc.item.digit)
    &&& pc.item.kind == 2 && !pc.item.digit && !pc.item.one ==> pc.item.pair == pair_set(cls_members(p, j))
    &&& pc.item.digit ==> pc.item.kind == 2 && !pc.item.pair && !pc.item.negated && dig_bits(pc.item.bits)
    &&& pc.item.one ==> pc.item.kind == 2 && !pc.item.pair && pc.item.negated
    &&& pc.item.end == j + tok_len(p, j)
    &&& pc.next == j + piece_len(p, j)
    &&& pc.next <= p.len()
    &&& (pc.quant != 0) == quant_at(p, j)
    &&& pc.quant != 0 ==> quant_unit(pc.quant) && pc.quant == p[j + tok_len(p, j)].spec_value()
    &&& (pc.suffix != 0) == suffix_at(p, j)
    &&& pc.suffix != 0 ==> pc.suffix == p[j + tok_len(p, j) + 1].spec_value()
    &&& it_tok(pc.item, c) == pat_tok(p, j, c)
    &&& pc_tok(pc, c) == pat_rtok(p, j, c)
}

/// `bits` is the bitmap of the digits.
spec fn dig_bits(bits: [u8; 32]) -> bool {
    forall|x: u32| #[trigger] bit_set(bits, x) <==> 0x30 <= x <= 0x39
}

/// The bitmap of the digits, `\d`'s: bytes 6 and 7.
fn digit_bits() -> (b: [u8; 32])
    ensures
        dig_bits(b),
{
    let mut b = [0u8; 32];
    proof {
        broadcast use vstd::array::group_array_axioms;

        assert forall|c: u32| !(#[trigger] bit_set(b, c)) by {
            if c < 256 {
                assert((c >> 3u32) < 32u32) by (bit_vector)
                    requires
                        c < 256u32,
                ;
                assert(b[(c >> 3) as int] == 0u8);
                assert((0u8 & (1u8 << (c & 7u32))) == 0u8) by (bit_vector);
            }
        }
    }
    crate::compile::set_bits(&mut b, 0x30, 0x39);
    proof {
        assert forall|x: u32| #[trigger] bit_set(b, x) <==> 0x30 <= x <= 0x39 by {
            if x >= 256 {
                assert(!bit_set(b, x));
            }
        }
    }
    b
}

/// The bitmap `bits` holds the character `a` and no other.
pub(super) open spec fn only_bit(bits: [u8; 32], a: u32) -> bool {
    forall|x: u32| #[trigger] bit_set(bits, x) <==> x == a
}

/// The one character the bitmap `bits` holds, if it holds just one.
pub(super) fn one_bit(bits: &[u8; 32]) -> (r: Option<u32>)
    ensures
        r matches Some(a) ==> a < 256 && only_bit(*bits, a),
        r is None ==> forall|a: u32| !#[trigger] only_bit(*bits, a),
{
    let mut found: Option<u32> = None;
    let mut c: u32 = 0;
    while c < 256
        invariant
            c <= 256,
            found matches Some(a) ==> a < c && bit_set(*bits, a) && forall|x: u32| x < c && #[trigger] bit_set(*bits, x) ==> x == a,
            found is None ==> forall|x: u32| x < c ==> !#[trigger] bit_set(*bits, x),
        decreases 256 - c,
    {
        proof {
            assert(c >> 3 < 32 && c & 7 < 8) by (bit_vector)
                requires
                    c < 256,
            ;
        }
        if bits[(c >> 3) as usize] & (1u8 << (c & 7)) != 0 {
            proof {
                assert(bit_set(*bits, c));
            }
            if let Some(_a) = found {
                proof {
                    // Two characters: `_a` and `c`.
                    assert forall|b: u32| !#[trigger] only_bit(*bits, b) by {
                        if only_bit(*bits, b) {
                            assert(bit_set(*bits, _a) && bit_set(*bits, c));
                        }
                    }
                }
                return None;
            }
            found = Some(c);
        }
        c += 1;
    }
    proof {
        assert forall|x: u32| x >= 256 implies !#[trigger] bit_set(*bits, x) by {}
        if found is None {
            assert forall|b: u32| !#[trigger] only_bit(*bits, b) by {
                if only_bit(*bits, b) {
                    assert(bit_set(*bits, b));
                }
            }
        }
    }
    found
}

/// Is `v` a quantifier ([`quant_unit`])?
fn is_quant(v: u32) -> (r: bool)
    ensures
        r == quant_unit(v),
{
    v == 0x2a || v == 0x2b || v == 0x3f
}

/// The piece at `j`, its item an escaped character or `\d` too when
/// `esc` (the grouped form's reader): `None` when no item is there.
#[verifier::spinoff_prover]
fn read_piece<U: CodeUnit>(pattern: &[U], j: usize, esc: bool, Ghost(c): Ghost<u32>) -> (r: Option<Piece>)
    requires
        j < pattern@.len(),
    ensures
        r matches Some(pc) ==> read_ok(pattern@, j as int, pc, c),
        r is Some && !esc ==> item_at(pattern@, j as int),
        r matches Some(pc) ==> (!esc ==> rseq_from(pattern@, j as int) == rseq_from(pattern@, pc.next as int)),
        r is Some && !esc ==> !esc_at(pattern@, j as int),
        item_at(pattern@, j as int) ==> r is Some,
        esc && esc_at(pattern@, j as int) ==> r is Some,
        esc && dig_at(pattern@, j as int) ==> r is Some,
        esc && not_at(pattern@, j as int) ==> r is Some,
        r matches Some(pc) ==> (!esc ==> !pc.item.one),
{
    let ghost p = pattern@;
    let n = pattern.len();
    let v = pattern[j].value();
    let hex = if esc && v == 0x5c {
        read_hex(pattern, j)
    } else {
        None
    };
    let item = if is_plain(v) {
        Item { kind: 0, ch: v, bits: [0u8; 32], negated: false, pair: false, digit: false, one: false, end: j + 1 }
    } else if v == 0x2e {
        Item { kind: 1, ch: 0, bits: [0u8; 32], negated: false, pair: false, digit: false, one: false, end: j + 1 }
    } else if esc && v == 0x5c && j + 1 < n && is_esc_unit(pattern[j + 1].value()) {
        Item { kind: 0, ch: pattern[j + 1].value(), bits: [0u8; 32], negated: false, pair: false, digit: false, one: false, end: j + 2 }
    } else if let Some(ch) = hex {
        // `\xHH` of a character a `\` would make itself.
        Item { kind: 0, ch, bits: [0u8; 32], negated: false, pair: false, digit: false, one: false, end: j + 4 }
    } else if esc && v == 0x5c && j + 1 < n && pattern[j + 1].value() == 0x64 {
        // `\d` is `[0-9]`, tested in place in a repeat's minimum.
        let b = digit_bits();
        let it = Item { kind: 2, ch: 0, bits: b, negated: false, pair: false, digit: true, one: false, end: j + 2 };
        proof {
            broadcast use vstd::iset::lemma_iset_new;

            assert(it_set(it) =~= dig_set());
            assert(it_tok(it, c) == Tok::Class(dig_set()));
        }
        it
    } else if v == 0x5b {
        let negated = j + 1 < n && pattern[j + 1].value() == 0x5e;
        let from = if negated {
            j + 2
        } else {
            j + 1
        };
        proof {
            lemma_cls_run(p, cls_from(p, j as int));
        }
        let (q, b) = cls_scan(pattern, from);
        // `[^c]` (upstream's `OP_NOT`) only for the grouped form's reader.
        let one = esc && negated && q - from == 1;
        if (q - from < 2 && !one) || q >= n || pattern[q].value() != 0x5d {
            proof {
                if item_at(p, j as int) {
                    assert(cls_at(p, j as int));
                }
                if not_at(p, j as int) {
                    cg_pcre2_syntax::subset::lemma_not_at(p, j as int);
                }
            }
            return None;
        }
        proof {
            if not_at(p, j as int) {
                cg_pcre2_syntax::subset::lemma_not_at(p, j as int);
            }
        }
        // A negated class of one character written as more, as `[^aa]`,
        // is left to the IR path, whose class it is.
        if negated && !one && one_bit(&b).is_some() {
            proof {
                if item_at(p, j as int) {
                    assert(cls_at(p, j as int));
                    let items = cls_items(p, from as int);
                    let (x, y) = choose|x: int, y: int| x != y && class_has(items, items.len() as int, x) && class_has(
                        items,
                        items.len() as int,
                        y,
                    );
                    cg_pcre2_syntax::subset::lemma_class_has_good(items, x);
                    cg_pcre2_syntax::subset::lemma_class_has_good(items, y);
                    assert(bit_set(b, x as u32) && bit_set(b, y as u32));
                }
            }
            return None;
        }
        if one {
            // `[^c]`: the negated class of `c`, which lacks the not mark.
            let it = Item { kind: 2, ch: pattern[from].value(), bits: b, negated, pair: false, digit: false, one, end: q + 1 };
            proof {
                broadcast use vstd::iset::lemma_iset_new;

                lemma_cls_run(p, from as int);
                let ch = p[from as int].spec_value();
                let items = cls_items(p, from as int);
                assert(items == seq![ClassItem::Literal(ch)]);
                assert forall|x: u32| #[trigger] bit_set(b, x) <==> x == ch by {
                    if class_has(items, 1, x as int) {
                        let k = choose|k: int| 0 <= k < 1 && #[trigger] item_has(items[k], x as int);
                        assert(k == 0);
                    }
                    if x == ch {
                        assert(item_has(items[0], x as int));
                    }
                }
                assert(not_at(p, j as int));
                assert(it_set(it) =~= not_set(ch));
                assert(it_tok(it, c) == Tok::Class(not_set(ch)));
                assert(!cls_at(p, j as int));
                assert(pat_tok(p, j as int, c) == Tok::Class(not_set(ch)));
            }
            it
        } else {
        // A positive class of two case partners is the first matched
        // caselessly (tested in place, `pair`), but for `odd_case`
        // letters, whose casing reads Unicode's case data or Turkish
        // casing: those are left to the IR path, as is a longer class of
        // just a case pair's characters, which is no such class.
        let two = q - from == 2;
        let pair = !negated && two && is_case_partners(pattern[from].value(), pattern[from + 1].value());
        if pair && is_odd_case(pattern[from].value()) {
            proof {
                if item_at(p, j as int) {
                    assert(cls_at(p, j as int));
                }
            }
            return None;
        }
        if !negated && !two && pair_bits(&b) {
            proof {
                broadcast use vstd::iset::lemma_iset_new;

                if item_at(p, j as int) {
                    assert(cls_at(p, j as int));
                    assert(ISet::new(|x: u32| bit_set(b, x)) =~= cls_members(p, j as int));
                }
            }
            return None;
        }
        proof {
            broadcast use vstd::iset::lemma_iset_new;

            let members = cls_members(p, j as int);
            if negated {
                // Two characters or more: the first atom's, and another,
                // as the bitmap holds no one character alone.
                lemma_cls_run(p, from as int);
                let items = cls_items(p, from as int);
                let x = p[from as int].spec_value();
                assert(item_has(items[0], x as int));
                assert(class_has(items, items.len() as int, x as int));
                assert(bit_set(b, x));
                assert(!only_bit(b, x));
                let y = choose|y: u32| !(#[trigger] bit_set(b, y) <==> y == x);
                assert(class_has(items, items.len() as int, y as int));
                assert(cg_pcre2_syntax::subset::two_chars(items));
            }
            assert(ISet::new(|x: u32| bit_set(b, x) != negated) =~= members);
            assert(ISet::new(|x: u32| (bit_set(b, x) != negated) || (false && x == type_mark())) =~= members);
            if !negated {
                assert(ISet::new(|x: u32| bit_set(b, x)) =~= members);
            }
            assert(cls_at(p, j as int));
            let items = cls_items(p, from as int);
            if negated {
                assert(forall|k: int| 0 <= k < items.len() ==> good_item(#[trigger] items[k]));
                lemma_pair_negated(items);
            } else if two {
                lemma_pair_two(items, p[from as int].spec_value(), p[from + 1].spec_value());
            }
            assert(pair == pair_set(members));
        }
        let it = Item { kind: 2, ch: 0, bits: b, negated, pair, digit: false, one, end: q + 1 };
        proof {
            broadcast use vstd::iset::lemma_iset_new;

            assert(it_set(it) =~= cls_members(
                p,
                j as int,
            ));
            assert(it_tok(it, c) == Tok::Class(cls_members(p, j as int)));
        }
        it
        }
    } else {
        proof {
            if item_at(p, j as int) {
                assert(!cls_at(p, j as int));
                assert(seq_unit(v));
            }
        }
        return None;
    };
    proof {
        lemma_cls_run(p, cls_from(p, j as int));
        if item.kind != 2 {
            assert(!cls_at(p, j as int));
        }
        assert(item.end == j + tok_len(p, j as int));
    }
    let q = item.end;
    let quant = if q < n && is_quant(pattern[q].value()) {
        pattern[q].value()
    } else {
        0
    };
    let suffix = if quant != 0 && q + 1 < n && (pattern[q + 1].value() == 0x3f || pattern[q + 1].value() == 0x2b) {
        pattern[q + 1].value()
    } else {
        0
    };
    let next = q + (if quant != 0 {
        1usize
    } else {
        0usize
    }) + (if suffix != 0 {
        1usize
    } else {
        0usize
    });
    let pc = Piece { item, quant, suffix, next };
    proof {
        assert(it_tok(pc.item, c) == pat_tok(p, j as int, c));
        assert(pat_greed(p, j as int) == suffix_greed(suffix));
        assert(pc_tok(pc, c) == pat_rtok(p, j as int, c));
    }
    Some(pc)
}

/// A piece read at `j` that is no class opens none: no code unit of it is
/// `[`.
proof fn lemma_piece_no_bracket<U: CodeUnit>(p: Seq<U>, j: int, pc: Piece, c: u32)
    requires
        read_ok(p, j, pc, c),
        item_at(p, j),
        pc.item.kind != 2,
    ensures
        forall|k: int| j <= k < pc.next ==> (#[trigger] p[k]).spec_value() != 0x5b,
{
    assert(!cls_at(p, j));
    assert(!esc_at(p, j) && !dig_at(p, j));
    assert(tok_len(p, j) == 1);
    assert forall|k: int| j <= k < pc.next implies (#[trigger] p[k]).spec_value() != 0x5b by {
        if k > j + 1 {
            assert(suffix_at(p, j));
        } else if k == j + 1 {
            assert(quant_at(p, j));
        }
    }
}

/// The piece at `j` of a sequence of pieces, and the pieces after it: its
/// token is `ts`'s at `t`, and the tokens after it are the rest of `ts`.
proof fn lemma_rtoks_next<U: CodeUnit>(p: Seq<U>, j: int, c: u32, ts: Seq<Tok>, t: int)
    requires
        0 <= j < p.len(),
        0 <= t <= ts.len(),
        pat_rtoks(p, j, c) == ts.subrange(t, ts.len() as int),
    ensures
        t < ts.len(),
        ts[t] == pat_rtok(p, j, c),
        pat_rtoks(p, j + piece_len(p, j), c) == ts.subrange(t + 1, ts.len() as int),
{
    let rest = pat_rtoks(p, j + piece_len(p, j), c);
    assert(pat_rtoks(p, j, c) == seq![pat_rtok(p, j, c)] + rest);
    assert(ts.subrange(t, ts.len() as int)[0] == ts[t]);
    assert(ts.subrange(t + 1, ts.len() as int) =~= ts.subrange(t, ts.len() as int).subrange(1, ts.len() - t));
    assert((seq![pat_rtok(p, j, c)] + rest).subrange(1, ts.len() - t) =~= rest);
}

// ---- Auto-possessification of the pieces ----

/// Bit `k` of a byte is set in `x & y` just where it is in both, and in
/// `!x` just where it is not in `x`.
proof fn lemma_byte_bits(x: u8, y: u8, k: u32)
    requires
        k < 8,
    ensures
        ((x & y) & (1u8 << k) != 0) == ((x & (1u8 << k) != 0) && (y & (1u8 << k) != 0)),
        ((!x) & (1u8 << k) != 0) == (x & (1u8 << k) == 0),
        (0u8 & (1u8 << k)) == 0,
{
    assert(((x & y) & (1u8 << k) != 0) == ((x & (1u8 << k) != 0) && (y & (1u8 << k) != 0))) by (bit_vector)
        requires
            k < 8u32;
    assert(((!x) & (1u8 << k) != 0) == (x & (1u8 << k) == 0)) by (bit_vector)
        requires
            k < 8u32;
    assert((0u8 & (1u8 << k)) == 0) by (bit_vector);
}

/// A byte that is not zero has a bit set.
proof fn lemma_byte_some_bit(x: u8) -> (k: u32)
    requires
        x != 0,
    ensures
        k < 8,
        (x & (1u8 << k)) != 0,
{
    assert((x & (1u8 << 0u32)) != 0 || (x & (1u8 << 1u32)) != 0 || (x & (1u8 << 2u32)) != 0 || (x & (1u8 << 3u32)) != 0
        || (x & (1u8 << 4u32)) != 0 || (x & (1u8 << 5u32)) != 0 || (x & (1u8 << 6u32)) != 0 || (x & (1u8 << 7u32)) != 0)
        by (bit_vector)
        requires
            x != 0u8;
    if (x & (1u8 << 0u32)) != 0 {
        0
    } else if (x & (1u8 << 1u32)) != 0 {
        1
    } else if (x & (1u8 << 2u32)) != 0 {
        2
    } else if (x & (1u8 << 3u32)) != 0 {
        3
    } else if (x & (1u8 << 4u32)) != 0 {
        4
    } else if (x & (1u8 << 5u32)) != 0 {
        5
    } else if (x & (1u8 << 6u32)) != 0 {
        6
    } else {
        7
    }
}

/// The byte and the bit of a character `x` below 256, as [`bit_set`]
/// reads them; and the character of byte `b`, bit `k`.
proof fn lemma_char_bit(x: u32, b: u32, k: u32)
    ensures
        x < 256 ==> (x >> 3) < 32 && (x & 7) < 8,
        b < 32 && k < 8 ==> (((b << 3) | k) >> 3) == b && (((b << 3) | k) & 7) == k && ((b << 3) | k) < 256,
{
    assert(x < 256 ==> (x >> 3) < 32 && (x & 7) < 8) by (bit_vector);
    assert(b < 32 && k < 8 ==> (((b << 3) | k) >> 3) == b && (((b << 3) | k) & 7) == k && ((b << 3) | k) < 256) by (bit_vector);
}

/// The characters below 256 an item that is no `.` holds, as a bitmap: a
/// character written caselessly (`caseless`) and its flip.
fn item_mask(it: &Item, caseless: bool, Ghost(c): Ghost<u32>) -> (r: [u8; 32])
    requires
        it.kind == 0 || it.kind == 2,
        it.kind == 0 ==> it.ch <= 0x7f,
        caseless == (c & opt::CASELESS != 0),
    ensures
        forall|x: u32| x < 256 ==> (#[trigger] bit_set(r, x) <==> tok_has(it_tok(*it, c), x)),
{
    broadcast use vstd::array::group_array_axioms;
    broadcast use vstd::iset::lemma_iset_new;

    if it.kind == 0 {
        let mut m = [0u8; 32];
        proof {
            assert forall|x: u32| !(#[trigger] bit_set(m, x)) by {
                if x < 256 {
                    lemma_char_bit(x, 0, 0);
                    assert(m[(x >> 3) as int] == 0u8);
                    lemma_byte_bits(0, 0, x & 7);
                }
            }
        }
        crate::compile::set_bits(&mut m, it.ch, it.ch);
        if caseless {
            let o = flip(it.ch);
            crate::compile::set_bits(&mut m, o, o);
        }
        m
    } else if !it.negated {
        it.bits
    } else {
        let mut m = [0u8; 32];
        let mut k: usize = 0;
        while k < 32
            invariant
                k <= 32,
                forall|b: int| 0 <= b < k ==> #[trigger] m[b] == !it.bits[b],
            decreases 32 - k,
        {
            m[k] = !it.bits[k];
            k += 1;
        }
        proof {
            assert forall|x: u32| x < 256 implies (#[trigger] bit_set(m, x) <==> tok_has(it_tok(*it, c), x)) by {
                lemma_char_bit(x, 0, 0);
                lemma_byte_bits(it.bits[(x >> 3) as int], 0, x & 7);
            }
        }
        m
    }
}

/// What the start bits read of the piece `pc` written under the compile
/// options `c` ([`el_desc`], verus/theorems/DE1.md, item 13): whether they
/// give up on it (`.`), the characters it adds, and whether the scan goes
/// on past it (a repeat with no least count).
fn piece_desc(pc: &Piece, caseless: bool, Ghost(c): Ghost<u32>) -> (r: (bool, [u8; 32], bool))
    requires
        pc.item.kind <= 2,
        pc.item.kind == 0 ==> pc.item.ch <= 0x7f,
        pc.item.one ==> pc.item.kind == 2 && pc.item.negated,
        pc.quant != 0 ==> quant_unit(pc.quant),
        caseless == (c & opt::CASELESS != 0),
    ensures
        el_desc(0, r.0, r.1, r.2, GTok::P(pc_tok(*pc, c))),
{
    let next = pc.quant == 0x2a || pc.quant == 0x3f;
    if pc.item.kind == 1 || pc.item.one {
        proof {
            broadcast use vstd::iset::lemma_iset_new;

            if pc.item.one {
                // `[^c]` (`OP_NOT`): the start bits give up on it.
                assert(it_set(pc.item).contains(256u32));
                assert(!it_set(pc.item).contains(not_mark()));
            }
        }
        return (true, pc.item.bits, next);
    }
    let mask = item_mask(&pc.item, caseless, Ghost(c));
    proof {
        broadcast use vstd::iset::lemma_iset_new;

        let t = pc_tok(*pc, c);
        let it = it_tok(pc.item, c);
        assert(!tfail(t));
        assert forall|x: u32| #[trigger] bit_set(mask, x) <==> tset(t).contains(x) by {
            if x < 256 {
                assert(bit_set(mask, x) <==> tok_has(it, x));
                if pc.item.kind == 0 && !(caseless && letter(pc.item.ch)) {
                    assert(ascii_flip(pc.item.ch) == pc.item.ch || !caseless);
                }
            } else {
                assert(!bit_set(mask, x));
                if pc.item.kind == 0 {
                    assert(ascii_flip(pc.item.ch) < 0x80);
                }
            }
        }
    }
    (false, mask, next)
}

/// Whether no character below 256 is in both `a` and `b`.
fn disjoint(a: &[u8; 32], b: &[u8; 32]) -> (r: bool)
    ensures
        r == forall|x: u32| x < 256 ==> !(#[trigger] bit_set(*a, x) && bit_set(*b, x)),
{
    broadcast use vstd::array::group_array_axioms;

    let mut k: usize = 0;
    while k < 32
        invariant
            k <= 32,
            forall|x: u32| x < 256 && (x >> 3) < k ==> !(#[trigger] bit_set(*a, x) && bit_set(*b, x)),
        decreases 32 - k,
    {
        let z = a[k] & b[k];
        if z != 0 {
            proof {
                let s = lemma_byte_some_bit(z);
                lemma_byte_bits(a[k as int], b[k as int], s);
                lemma_char_bit(0, k as u32, s);
                let x = ((k as u32) << 3) | s;
                assert(bit_set(*a, x) && bit_set(*b, x));
            }
            return false;
        }
        proof {
            assert forall|x: u32| x < 256 && (x >> 3) < k + 1 implies !(#[trigger] bit_set(*a, x) && bit_set(*b, x)) by {
                if (x >> 3) == k {
                    lemma_char_bit(x, 0, 0);
                    lemma_byte_bits(a[k as int], b[k as int], x & 7);
                    lemma_byte_bits(0, 0, x & 7);
                }
            }
        }
        k += 1;
    }
    proof {
        assert forall|x: u32| x < 256 implies !(#[trigger] bit_set(*a, x) && bit_set(*b, x)) by {
            lemma_char_bit(x, 0, 0);
        }
    }
    true
}

/// Whether what follows a repeat of the item `bt`, a character or a class
/// of the bitmap `bmask`, from the piece at `j0`, token `t0`, on lets it
/// be possessive, `greedy` or not ([`walk_from`] of the pieces' tokens
/// `ts` from `t0`). A lookahead, not a pass: it reads the pieces after
/// the repeat up to the first that decides, and none from token
/// [`POSSESS_MAX`] on, where [`compile`] declines a pattern with a
/// repeat. Its answer is `walk_from`'s when the pieces from `j0` are a
/// sequence ([`rseq_from`]), fewer than `POSSESS_MAX` in all.
#[allow(clippy::too_many_arguments)]
fn walk<U: CodeUnit>(
    pattern: &[U],
    j0: usize,
    t0: usize,
    bmask: &[u8; 32],
    greedy: bool,
    caseless: bool,
    Ghost(bt): Ghost<Tok>,
    Ghost(c): Ghost<u32>,
    Ghost(ts): Ghost<Seq<Tok>>,
) -> (r: bool)
    requires
        j0 <= pattern@.len(),
        t0 <= ts.len(),
        pat_rtoks(pattern@, j0 as int, c) == ts.subrange(t0 as int, ts.len() as int),
        tok_set(bt),
        caseless == (c & opt::CASELESS != 0),
        forall|x: u32| x < 256 ==> (#[trigger] bit_set(*bmask, x) <==> tok_has(bt, x)),
    ensures
        rseq_from(pattern@, j0 as int) && ts.len() < POSSESS_MAX ==> r == walk_from(ts, bt, greedy, t0 as int),
{
    let n = pattern.len();
    let mut j = j0;
    let mut t = t0;
    while j < n
        invariant
            n == pattern@.len(),
            j <= n,
            rseq_from(pattern@, j0 as int) ==> rseq_from(pattern@, j as int),
            t <= ts.len(),
            pat_rtoks(pattern@, j as int, c) == ts.subrange(t as int, ts.len() as int),
            walk_from(ts, bt, greedy, t0 as int) == walk_from(ts, bt, greedy, t as int),
            tok_set(bt),
            caseless == (c & opt::CASELESS != 0),
            forall|x: u32| x < 256 ==> (#[trigger] bit_set(*bmask, x) <==> tok_has(bt, x)),
        decreases n - j,
    {
        let ghost p = pattern@;
        if t >= POSSESS_MAX {
            return false;
        }
        let Some(pc) = read_piece(pattern, j, false, Ghost(c)) else {
            return false;
        };
        proof {
            lemma_rtoks_next(p, j as int, c, ts, t as int);
            lemma_rep_tok(it_tok(pc.item, c), c);
        }
        if pc.item.kind == 1 {
            proof {
                assert(it_tok(pc.item, c) is Any || it_tok(pc.item, c) is AnyNl);
                assert(!apart(bt, it_tok(pc.item, c)));
                assert(!walk_from(ts, bt, greedy, t as int));
            }
            return false;
        }
        let m = item_mask(&pc.item, caseless, Ghost(c));
        if !disjoint(bmask, &m) {
            proof {
                assert(exists|x: u32| x < 256 && #[trigger] bit_set(*bmask, x) && bit_set(m, x));
                let x = choose|x: u32| x < 256 && #[trigger] bit_set(*bmask, x) && bit_set(m, x);
                assert(tok_has(bt, x) && tok_has(it_tok(pc.item, c), x));
                assert(!apart(bt, it_tok(pc.item, c)));
                assert(!walk_from(ts, bt, greedy, t as int));
            }
            return false;
        }
        proof {
            assert forall|x: u32| x < 256 implies !(#[trigger] tok_has(bt, x) && tok_has(it_tok(pc.item, c), x)) by {
                assert(bit_set(*bmask, x) == tok_has(bt, x));
                assert(bit_set(m, x) == tok_has(it_tok(pc.item, c), x));
            }
            assert(apart(bt, it_tok(pc.item, c)));
        }
        if pc.quant == 0 || pc.quant == 0x2b {
            return true;
        }
        j = pc.next;
        t += 1;
    }
    proof {
        assert(pat_rtoks(pattern@, j as int, c) =~= Seq::<Tok>::empty());
    }
    greedy
}

// ---- The direct emit ----

/// Auto-possessification is on under `options`: neither
/// `PCRE2_NO_AUTO_POSSESS` nor the optimization flags turn it off (a
/// sequence's IR has the caller's options, so `(*NO_AUTO_POSSESS)` is not
/// among them).
pub(crate) open spec fn possess_opts(options: &CompileOptions) -> bool {
    options.options & NO_AUTO_POSSESS == 0 && options.optimization_flags & OPTIM_AUTO_POSSESS != 0
}

/// The tokens the direct emit compiles a sequence of pieces `p` to: its
/// pieces' ([`pat_otoks`], after its `(?i)` if any), each repeat
/// auto-possessification chooses made possessive ([`possessed`]).
pub(crate) open spec fn direct_toks<U: CodeUnit>(p: Seq<U>, options: &CompileOptions) -> Seq<Tok> {
    possessed(pat_otoks(p, options.options), possess_opts(options))
}

/// Does `pattern` open with `(?i)` ([`opt_pre`])?
fn has_pre<U: CodeUnit>(pattern: &[U]) -> (r: bool)
    ensures
        r == opt_pre(pattern@),
{
    pattern.len() >= 4 && pattern[0].value() == 0x28 && pattern[1].value() == 0x3f && pattern[2].value() == 0x69
        && pattern[3].value() == 0x29
}

/// Which repeats of a sequence are possessive, for its tier-up
/// ([`compile_possess`]): bit `i` for its `i`th repeat, with the number
/// of repeats; `None` past 64 repeats.
pub(crate) type Mask = Option<(u64, u32)>;

/// The repeats among the first `t` pieces of `ts`.
pub(crate) open spec fn reps_before(ts: Seq<Tok>, t: int) -> int
    decreases t,
{
    if t <= 0 {
        0
    } else {
        reps_before(ts, t - 1) + if ts[t - 1] is Rep {
            1int
        } else {
            0int
        }
    }
}

/// `t` is a possessive repeat.
pub(crate) open spec fn rep_poss(t: Tok) -> bool {
    t matches Tok::Rep(_, _, _, g) && g == Greed::Possessive
}

/// Bit `i` of `m`.
pub(crate) open spec fn bit(m: u64, i: int) -> bool {
    0 <= i < 64 && (m >> (i as u64)) & 1 == 1
}

/// Each repeat among the first `t` pieces of `ts` is possessive exactly
/// where its bit of `m` is set, at its rank among the repeats.
pub(crate) open spec fn mask_upto(ts: Seq<Tok>, t: int, m: u64) -> bool {
    forall|k: int| 0 <= k < t && #[trigger] ts[k] is Rep ==> reps_before(ts, k) < 64 && bit(m, reps_before(ts, k)) == rep_poss(ts[k])
}

/// `mask`, when it is some, is the possessive repeats of `ts`: one bit
/// for each of its repeats ([`mask_upto`]).
pub(crate) open spec fn mask_is(ts: Seq<Tok>, mask: Mask) -> bool {
    mask matches Some((m, n)) ==> n == reps_before(ts, ts.len() as int) && mask_upto(ts, ts.len() as int, m)
}

/// The repeats before a piece are fewer than those before a later piece,
/// when the piece is a repeat.
pub(crate) proof fn lemma_reps_before_mono(ts: Seq<Tok>, k: int, t: int)
    requires
        0 <= k < t <= ts.len(),
    ensures
        reps_before(ts, k) <= reps_before(ts, t),
        ts[k] is Rep ==> reps_before(ts, k) < reps_before(ts, t),
    decreases t - k,
{
    if k + 1 < t {
        lemma_reps_before_mono(ts, k, t - 1);
        assert(reps_before(ts, t) == reps_before(ts, t - 1) + if ts[t - 1] is Rep { 1int } else { 0int });
    } else {
        assert(reps_before(ts, k + 1) == reps_before(ts, k) + if ts[k] is Rep { 1int } else { 0int });
    }
}

/// No count of repeats is negative.
pub(crate) proof fn lemma_reps_nonneg(ts: Seq<Tok>, t: int)
    ensures
        0 <= reps_before(ts, t),
    decreases t,
{
    if t > 0 {
        lemma_reps_nonneg(ts, t - 1);
    }
}

/// A run of pieces that are no repeats leaves the count and the mask as
/// they were.
proof fn lemma_reps_run(ts: Seq<Tok>, t: int, e: int, m: u64)
    requires
        0 <= t <= e <= ts.len(),
        forall|k: int| t <= k < e ==> !(#[trigger] ts[k] is Rep),
    ensures
        reps_before(ts, e) == reps_before(ts, t),
        mask_upto(ts, t, m) ==> mask_upto(ts, e, m),
    decreases e - t,
{
    if t < e {
        lemma_reps_run(ts, t, e - 1, m);
        assert(reps_before(ts, e) == reps_before(ts, e - 1) + if ts[e - 1] is Rep { 1int } else { 0int });
    }
}

/// Bit `j` of `m` with bit `i` set is set at `i` and `m`'s elsewhere.
proof fn lemma_bit_set(m: u64, i: u64, j: u64)
    requires
        i < 64,
        j < 64,
    ensures
        ((m | (1u64 << i)) >> j) & 1 == if j == i {
            1u64
        } else {
            (m >> j) & 1
        },
{
    assert(((m | (1u64 << i)) >> j) & 1 == if j == i {
        1u64
    } else {
        (m >> j) & 1
    }) by (bit_vector)
        requires
            i < 64,
            j < 64,
    ;
}

/// No bit of 0 is set.
proof fn lemma_bit_zero(j: u64)
    requires
        j < 64,
    ensures
        !bit(0u64, j as int),
{
    assert((0u64 >> j) & 1 == 0) by (bit_vector);
}

/// The test of bit `i` of `m` is [`bit`].
pub(crate) proof fn lemma_bit_test(m: u64, i: u64)
    requires
        i < 64,
    ensures
        (m & (1u64 << i) != 0) == bit(m, i as int),
{
    assert((m & (1u64 << i) != 0) == ((m >> i) & 1 == 1)) by (bit_vector)
        requires
            i < 64,
    ;
}

/// A sequence with a repeat has fewer pieces than [`POSSESS_MAX`], so
/// that auto-possessification decides every repeat.
pub(crate) open spec fn rep_bound(ts: Seq<Tok>) -> bool {
    toks_rep(ts) ==> ts.len() < POSSESS_MAX
}

/// A piece that is no run of two or more literal characters, emitted as
/// its code ([`crate::compile::subset::tok_code`]), `classes` growing by
/// its class to `classes2`.
proof fn lemma_emit_piece<U: CodeUnit>(
    insts: Seq<Inst>,
    literals: Seq<Vec<U>>,
    classes: Seq<Class>,
    classes2: Seq<Class>,
    ts: Seq<Tok>,
    t: int,
)
    requires
        emitted(insts, literals, classes, ts, t),
        t < ts.len(),
        !long_at(ts, t),
        class_sets(classes2) == class_sets(classes) + tok_classes(ts[t]),
        forall|k: int| 0 <= k < classes2.len() ==> plain_class(#[trigger] classes2[k]),
    ensures
        emitted(insts + tok_code(ts[t], classes.len() as int), literals, classes2, ts, t + 1),
{
    let l = literals.len() as int;
    let nc = classes.len() as int;
    let d = tok_classes(ts[t]).len() as int;
    assert(seg_next(ts, t) == t + 1);
    assert(classes2.len() == nc + d) by {
        assert(class_sets(classes2).len() == classes2.len());
        assert(class_sets(classes).len() == classes.len());
    }
    assert(seq_code(ts, t, l, nc) == tok_code(ts[t], nc) + seq_code(ts, t + 1, l, nc + d));
    assert((insts + tok_code(ts[t], nc)) + seq_code(ts, t + 1, l, nc + d) =~= insts + seq_code(ts, t, l, nc));
    assert(seq_lits(ts, t) == seq_lits(ts, t + 1));
    assert(seq_classes(ts, t) == tok_classes(ts[t]) + seq_classes(ts, t + 1));
    assert(class_sets(classes2) + seq_classes(ts, t + 1) =~= class_sets(classes) + seq_classes(ts, t));
}

/// One of the first `t` tokens of `ts` is a repeat.
spec fn rep_upto(ts: Seq<Tok>, t: int) -> bool {
    exists|k: int| 0 <= k < t && #[trigger] ts[k] is Rep
}

/// A repeat is among the first `e` tokens of `ts` just when it is among
/// the first `t`, or one from `t` to `e` is a repeat.
proof fn lemma_rep_upto(ts: Seq<Tok>, t: int, e: int)
    requires
        0 <= t <= e <= ts.len(),
    ensures
        rep_upto(ts, e) == (rep_upto(ts, t) || exists|k: int| t <= k < e && #[trigger] ts[k] is Rep),
{
    if rep_upto(ts, e) {
        let k = choose|k: int| 0 <= k < e && #[trigger] ts[k] is Rep;
        if k >= t {
            assert(t <= k < e && ts[k] is Rep);
        }
    }
}

/// The run of plain characters from `i`, none repeated nor written
/// caselessly: where it ends, `j`, the tokens from `t` to
/// `t + j - i` its characters, and at `j` the end or a piece that is no
/// such character. The pieces from `j` are a sequence just when the
/// pieces from `i` are.
// Inlined into `engine::compile`, LLVM 22 spills the pattern pointer and reloads it per
// byte (#1062: -67 instructions a pattern on lit2); under a newer LLVM, measure again.
#[inline(never)]
fn plain_run<U: CodeUnit>(
    pattern: &[U],
    i: usize,
    caseless: bool,
    Ghost(c): Ghost<u32>,
    Ghost(ts): Ghost<Seq<Tok>>,
    Ghost(t): Ghost<int>,
) -> (j: usize)
    requires
        i <= pattern@.len(),
        0 <= t <= ts.len(),
        pat_rtoks(pattern@, i as int, c) == ts.subrange(t, ts.len() as int),
        caseless == (c & opt::CASELESS != 0),
    ensures
        i <= j <= pattern@.len(),
        t + (j - i) <= ts.len(),
        rseq_from(pattern@, i as int) == rseq_from(pattern@, j as int),
        pat_rtoks(pattern@, j as int, c) == ts.subrange(t + (j - i), ts.len() as int),
        forall|k: int| t <= k < t + (j - i) ==> #[trigger] ts[k] == Tok::Char(pattern@[i + k - t].spec_value()),
        forall|k: int| i <= k < j ==> (#[trigger] pattern@[k]).spec_value() <= 0x7f && plain(pattern@[k].spec_value() as u8),
        j < pattern@.len() ==> !(pattern@[j as int].spec_value() <= 0x7f && plain(pattern@[j as int].spec_value() as u8)
            && !quant_at(pattern@, j as int) && !caseless),
{
    let n = pattern.len();
    let mut j = i;
    let ghost mut tj: int = t;
    while !caseless && j < n && is_plain(pattern[j].value()) && !(j + 1 < n && is_quant(pattern[j + 1].value()))
        invariant
            n == pattern@.len(),
            i <= j <= n,
            0 <= t <= tj <= ts.len(),
            tj - t == j - i,
            rseq_from(pattern@, i as int) == rseq_from(pattern@, j as int),
            pat_rtoks(pattern@, j as int, c) == ts.subrange(tj, ts.len() as int),
            forall|k: int| t <= k < tj ==> #[trigger] ts[k] == Tok::Char(pattern@[i + k - t].spec_value()),
            forall|k: int| i <= k < j ==> (#[trigger] pattern@[k]).spec_value() <= 0x7f && plain(pattern@[k].spec_value() as u8),
            caseless == (c & opt::CASELESS != 0),
        decreases n - j,
    {
        proof {
            lemma_plain_tok(pattern@, j as int, c);
            assert(!quant_at(pattern@, j as int));
            lemma_rtoks_next(pattern@, j as int, c, ts, tj);
            assert(piece_len(pattern@, j as int) == 1);
            assert(rseq_from(pattern@, j as int) == rseq_from(pattern@, j + 1));
            assert forall|k: int| t <= k < tj + 1 implies #[trigger] ts[k] == Tok::Char(pattern@[i + k - t].spec_value()) by {}
        }
        j += 1;
        proof {
            tj = tj + 1;
        }
    }
    proof {
        if j < n && pattern@[j as int].spec_value() <= 0x7f && plain(pattern@[j as int].spec_value() as u8) && !caseless {
            lemma_plain_tok(pattern@, j as int, c);
            assert(j + 1 < n && quant_unit(pattern@[j + 1].spec_value()));
        }
    }
    j
}

/// The run of plain characters from `i` to `j`, tokens `t` to `tj` of
/// `ts`: one `Literal` for two or more characters, else its `Char`;
/// false when it cannot allocate. Its code is the run's when `ok`, the
/// code before it then emitted.
// The literal table holds fewer entries than the pattern has units,
// below `SEQ_MAX`, so `as u32` keeps an index's value.
#[allow(clippy::cast_possible_truncation)]
#[verifier::spinoff_prover]
#[allow(clippy::too_many_arguments)]
fn emit_run<U: CodeUnit>(
    pattern: &[U],
    i: usize,
    j: usize,
    insts: &mut Vec<Inst>,
    literals: &mut Vec<Vec<U>>,
    Ghost(classes): Ghost<Seq<Class>>,
    Ghost(ts): Ghost<Seq<Tok>>,
    Ghost(t): Ghost<int>,
    Ghost(ok): Ghost<bool>,
) -> (r: bool)
    requires
        i <= j <= pattern@.len(),
        pattern@.len() < SEQ_MAX,
        0 <= t,
        t + (j - i) <= ts.len(),
        ts.len() <= pattern@.len(),
        forall|k: int| t <= k < t + (j - i) ==> #[trigger] ts[k] == Tok::Char(pattern@[i + k - t].spec_value()),
        t + (j - i) == ts.len() || !lit_at(ts, t + (j - i)),
        ok ==> emitted(old(insts)@, old(literals)@, classes, ts, t),
    ensures
        r && ok ==> emitted(final(insts)@, final(literals)@, classes, ts, t + (j - i)),
{
    let ghost tj = t + (j - i);
    proof {
        assert forall|k: int| t <= k < tj implies lit_at(ts, k) by {}
        lemma_run_len_exact(ts, t, tj);
    }
    if j - i >= 2 {
        let Some(run) = units(pattern, i, j) else {
            return false;
        };
        proof {
            assert(unit_values(run@) =~= kind_chars(ts, t, tj));
        }
        let idx = literals.len() as u32;
        proof {
            if ok {
                lemma_emit_run(insts@, literals@, classes, ts, t, tj, run);
            }
        }
        if crate::compile::push_kept(literals, run).is_err() || try_push(insts, Inst::Literal(idx)).is_err() {
            return false;
        }
    } else if j > i {
        let inst = Inst::Char(pattern[i].value());
        proof {
            assert(ts[t] == Tok::Char(pattern@[i as int].spec_value()));
            assert(tok_code(ts[t], classes.len() as int) == seq![inst]);
            assert(class_sets(classes) =~= class_sets(classes) + tok_classes(ts[t]));
            if ok {
                lemma_emit_piece(insts@, literals@, classes, classes, ts, t);
            }
            assert(insts@.push(inst) == insts@ + seq![inst]);
        }
        if try_push(insts, inst).is_err() {
            return false;
        }
    }
    true
}

/// The repeat mode of a repeated piece read: as written, `UNGREEDY`
/// applied, or possessive where auto-possessification makes it so (`on`)
/// from what follows it ([`chosen_at`] of the pieces' tokens `ts` at `t`),
/// when the pieces after it are a sequence, fewer than [`POSSESS_MAX`] in
/// all ([`walk`]).
#[allow(clippy::too_many_arguments)]
fn rep_mode_of<U: CodeUnit>(
    pattern: &[U],
    pc: &Piece,
    t: usize,
    on: bool,
    ungreedy: bool,
    caseless: bool,
    Ghost(c): Ghost<u32>,
    Ghost(ts): Ghost<Seq<Tok>>,
) -> (r: RepeatMode)
    requires
        pc.quant != 0,
        pc.item.kind <= 2,
        pc.item.kind == 0 ==> pc.item.ch <= 0x7f,
        pc.next <= pattern@.len(),
        t < ts.len(),
        ts.len() <= pattern@.len(),
        ts[t as int] == pc_tok(*pc, c),
        pat_rtoks(pattern@, pc.next as int, c) == ts.subrange(t + 1, ts.len() as int),
        ungreedy == (c & opt::UNGREEDY != 0),
        caseless == (c & opt::CASELESS != 0),
    ensures
        rseq_from(pattern@, pc.next as int) && ts.len() < POSSESS_MAX ==> r == crate::compile::subset::rep_mode(
            if on && chosen_at(ts, t as int) {
                Greed::Possessive
            } else {
                rep_greed(suffix_greed(pc.suffix), c)
            },
        ),
{
    let written = if pc.suffix == 0x3f {
        Greed::Lazy
    } else if pc.suffix == 0x2b {
        Greed::Possessive
    } else {
        Greed::Greedy
    };
    let g = if ungreedy {
        match written {
            Greed::Greedy => Greed::Lazy,
            Greed::Lazy => Greed::Greedy,
            Greed::Possessive => Greed::Possessive,
        }
    } else {
        written
    };
    let ghost bt = rep_tok(it_tok(pc.item, c), c);
    proof {
        lemma_rep_tok(it_tok(pc.item, c), c);
    }
    let mut chosen = false;
    if on && !matches!(g, Greed::Possessive) {
        chosen = if pc.item.kind == 1 {
            matches!(g, Greed::Greedy) && pc.next == pattern.len()
        } else {
            let m = item_mask(&pc.item, caseless, Ghost(c));
            walk(pattern, pc.next, t + 1, &m, matches!(g, Greed::Greedy), caseless, Ghost(bt), Ghost(c), Ghost(ts))
        };
    }
    proof {
        assert(g == rep_greed(suffix_greed(pc.suffix), c));
        if pc.item.kind == 1 {
            assert(bt is Any || bt is AnyNl);
            lemma_walk_dot(ts, bt, g == Greed::Greedy, t + 1);
            if pc.next < pattern.len() {
                assert(pat_rtoks(pattern@, pc.next as int, c).len() > 0);
            } else {
                assert(pat_rtoks(pattern@, pc.next as int, c) =~= Seq::<Tok>::empty());
            }
        }
        if rseq_from(pattern@, pc.next as int) && ts.len() < POSSESS_MAX {
            assert(chosen == (on && chosen_at(ts, t as int)));
        }
    }
    if chosen {
        RepeatMode::Possessive
    } else {
        match g {
            Greed::Greedy => RepeatMode::Greedy,
            Greed::Lazy => RepeatMode::Lazy,
            Greed::Possessive => RepeatMode::Possessive,
        }
    }
}

/// The greed a repeat mode compiles from
/// ([`crate::compile::subset::rep_mode`] reversed).
spec fn mode_greed(m: RepeatMode) -> Greed {
    match m {
        RepeatMode::Greedy => Greed::Greedy,
        RepeatMode::Lazy => Greed::Lazy,
        RepeatMode::Possessive => Greed::Possessive,
    }
}

/// The token of the piece `pc` under the compile options `c`, a repeat
/// of greed `g`.
spec fn piece_tok(pc: Piece, c: u32, g: Greed) -> Tok {
    if pc.quant != 0 {
        Tok::Rep(Box::new(rep_tok(it_tok(pc.item, c), c)), quant_min(pc.quant), quant_max(pc.quant), g)
    } else {
        it_tok(pc.item, c)
    }
}

/// An item read is one the emitter compiles: a character below 0x80,
/// `.`, or a class whose `pair` says it is a case pair's.
spec fn item_ok(it: Item, c: u32) -> bool {
    &&& it.kind <= 2
    &&& it.kind == 0 ==> it.ch <= 0x7f
    &&& it.kind == 2 ==> it.pair == pair_set(ISet::new(|x: u32| bit_set(it.bits, x) != it.negated))
    &&& it.digit ==> it.kind == 2 && !it.pair && !it.negated && dig_bits(it.bits)
    &&& it.one ==> it.kind == 2 && !it.pair && !it.digit && it.negated
}

/// The code of the piece `pc` ([`piece_tok`], its repeat of greed `g`
/// and mode `mode`): `RepeatOne` for a repeat, then its item's
/// instruction, a class's the class table's next entry.
// The class table holds fewer entries than the pattern has units, below
// `SEQ_MAX`, so `as u32` keeps an index's value.
#[allow(clippy::cast_possible_truncation)]
#[allow(clippy::too_many_arguments)]
#[verifier::spinoff_prover]
fn emit_code(
    pc: &Piece,
    mode: RepeatMode,
    caseless: bool,
    dotall: bool,
    insts: &mut Vec<Inst>,
    classes: &mut Vec<Class>,
    Ghost(c): Ghost<u32>,
    Ghost(g): Ghost<Greed>,
) -> (r: bool)
    requires
        item_ok(pc.item, c),
        pc.quant != 0 ==> mode == crate::compile::subset::rep_mode(g),
        caseless == (c & opt::CASELESS != 0),
        dotall == (c & opt::DOTALL != 0),
        old(classes)@.len() < SEQ_MAX,
    ensures
        r ==> final(insts)@ == old(insts)@ + tok_code(piece_tok(*pc, c, g), old(classes)@.len() as int),
        r ==> class_sets(final(classes)@) == class_sets(old(classes)@) + tok_classes(piece_tok(*pc, c, g)),
        r ==> final(classes)@.len() <= old(classes)@.len() + 1,
        r ==> forall|k: int| 0 <= k < old(classes)@.len() ==> #[trigger] final(classes)@[k] == old(classes)@[k],
        r ==> forall|k: int|
            old(classes)@.len() <= k < final(classes)@.len() ==> plain_class(#[trigger] final(classes)@[k]),
{
    let ghost ib = insts@;
    let ghost classes0 = classes@;
    let ghost nc0 = classes@.len() as int;
    let ghost t = piece_tok(*pc, c, g);
    proof {
        lemma_rep_tok(it_tok(pc.item, c), c);
    }
    if pc.quant != 0 {
        let min: u32 = if pc.quant == 0x2b {
            1
        } else {
            0
        };
        let max: u32 = if pc.quant == 0x3f {
            1
        } else {
            u32::MAX
        };
        if try_push(insts, Inst::RepeatOne { min, max, mode }).is_err() {
            return false;
        }
    }
    if pc.item.kind == 0 {
        // A character written caselessly is it or its flip, itself for a
        // character with no other case (upstream's `OP_CHARI`).
        let inst = if caseless {
            Inst::CharCaseless(pc.item.ch, flip(pc.item.ch))
        } else {
            Inst::Char(pc.item.ch)
        };
        if try_push(insts, inst).is_err() {
            return false;
        }
    } else if pc.item.kind == 1 {
        let inst = if dotall {
            Inst::Any
        } else {
            Inst::AnyNotNewline
        };
        if try_push(insts, inst).is_err() {
            return false;
        }
    } else {
        let class = Class {
            bits: pc.item.bits,
            ranges: Vec::new(),
            props: Vec::new(),
            negated: pc.item.negated,
            // A case pair's class is upstream's `OP_CHARI`, tested in place.
            in_place: if pc.item.pair {
                InPlace::Always
            } else if pc.item.digit {
                // `\d` is upstream's `OP_DIGIT`, tested in place in the
                // minimum.
                InPlace::Minimum
            } else {
                InPlace::Never
            },
            // A class opcode (`OP_CLASS`, `OP_NCLASS`), but for a case pair,
            // `\d` and `[^c]` (upstream's `OP_NOT`), #417.
            class_op: !pc.item.pair && !pc.item.digit && !pc.item.one,
        };
        let idx = classes.len() as u32;
        if crate::compile::push_kept(classes, class).is_err() {
            return false;
        }
        proof {
            broadcast use vstd::iset::lemma_iset_new;

            let v = it_set(pc.item);
            let w = ISet::new(|x: u32| ((bit_set(pc.item.bits, x) != pc.item.negated) || (pc.item.digit && x == type_mark())) && !(pc.item.one && x == op_mark()));
            // A case pair's set holds no 256, so its class is positive: no
            // class opcode, as `\d`'s and `[^c]`'s, holds `op_mark`, and any
            // other holds it just when negated (#417).
            if pc.item.pair && pc.item.negated {
                let s = ISet::new(|x: u32| bit_set(pc.item.bits, x) != pc.item.negated);
                assert(s.contains(256u32));
                let a = choose|a: u32| cg_pcre2_syntax::subset::letter(a) && !cg_pcre2_syntax::subset::odd_case(a)
                    && #[trigger] cg_pcre2_syntax::subset::pair_of(a) == s;
                assert(cg_pcre2_syntax::subset::pair_of(a).contains(256u32));
            }
            assert(crate::compile::subset::class_view(class).contains(op_mark()) == w.contains(op_mark()));
            assert(crate::compile::subset::class_view(class) =~= w);
            assert(!bit_set(pc.item.bits, not_mark()) && !bit_set(pc.item.bits, 256u32));
            reveal(crate::compile::subset::cview);
            if pc.item.one {
                // `[^c]`: its entry is the negated class's, the not mark
                // too.
                assert(cg_pcre2_syntax::subset::not_tset(v));
                assert(crate::compile::subset::cview(v) =~= w);
            } else {
                assert(v =~= w);
                assert(!cg_pcre2_syntax::subset::not_tset(v));
            }
            if pc.item.digit {
                crate::compile::subset::lemma_dig_in_place();
                assert(w =~= dig_set());
            } else {
                // Its view holds no type mark, or holds 256 too.
                assert(!bit_set(pc.item.bits, type_mark()) && !bit_set(pc.item.bits, 256u32));
                assert(w.contains(type_mark()) ==> w.contains(256u32));
                assert(w =~= ISet::new(|x: u32| (bit_set(pc.item.bits, x) != pc.item.negated) && !(pc.item.one && x == op_mark())));
                // `[^c]`'s view holds 256, so it is no case pair's: tested
                // in place nowhere, as without `op_mark` (#417).
                if pc.item.one {
                    assert(w.contains(256u32));
                    if cg_pcre2_syntax::subset::pair_set(w) {
                        let a = choose|a: u32| cg_pcre2_syntax::subset::letter(a) && !cg_pcre2_syntax::subset::odd_case(a)
                            && #[trigger] cg_pcre2_syntax::subset::pair_of(a) == w;
                        assert(cg_pcre2_syntax::subset::pair_of(a).contains(256u32));
                    }
                    assert(crate::compile::subset::in_place_of(w) == InPlace::Never);
                } else {
                    assert(w =~= ISet::new(|x: u32| bit_set(pc.item.bits, x) != pc.item.negated));
                    assert(w == ISet::new(|x: u32| bit_set(pc.item.bits, x) != pc.item.negated));
                }
            }
            assert(crate::compile::subset::class_view(class) == w);
            assert(class.in_place == crate::compile::subset::in_place_of(w));
            assert(crate::compile::subset::plain_class(class));
            assert(crate::compile::subset::cview(v) == crate::compile::subset::class_view(class));
        }
        if try_push(insts, Inst::Class(idx)).is_err() {
            return false;
        }
    }
    proof {
        assert(insts@ =~= ib + tok_code(t, nc0));
        assert(class_sets(classes@) =~= class_sets(classes0) + tok_classes(t));
    }
    true
}

/// The piece `pc` read at `j`, token `t` of `ts` and `pts` (its tokens
/// once possessed): `RepeatOne` for a repeat, possessive where
/// auto-possessification makes it so, then its item's instruction. Its
/// code is the piece's when `ok`, the code before it then emitted.
/// `Some` with whether it is a possessive repeat (`pts`' piece then is,
/// when `ok`); `None` when memory runs out.
#[verifier::spinoff_prover]
#[allow(clippy::too_many_arguments)]
fn emit_piece<U: CodeUnit>(
    pattern: &[U],
    pc: &Piece,
    t: usize,
    on: bool,
    ungreedy: bool,
    caseless: bool,
    dotall: bool,
    insts: &mut Vec<Inst>,
    Ghost(literals): Ghost<Seq<Vec<U>>>,
    classes: &mut Vec<Class>,
    Ghost(c): Ghost<u32>,
    Ghost(j): Ghost<int>,
    Ghost(ts): Ghost<Seq<Tok>>,
    Ghost(pts): Ghost<Seq<Tok>>,
    Ghost(ok): Ghost<bool>,
) -> (r: Option<bool>)
    requires
        pattern@.len() < SEQ_MAX,
        read_ok(pattern@, j, *pc, c),
        ok ==> rseq_from(pattern@, pc.next as int),
        ok && pc.quant != 0 ==> ts.len() < POSSESS_MAX,
        t < ts.len(),
        ts.len() <= pattern@.len(),
        ts[t as int] == pat_rtok(pattern@, j, c),
        pat_rtoks(pattern@, pc.next as int, c) == ts.subrange(t + 1, ts.len() as int),
        ungreedy == (c & opt::UNGREEDY != 0),
        caseless == (c & opt::CASELESS != 0),
        dotall == (c & opt::DOTALL != 0),
        pts == possessed(ts, on),
        !(pc_tok(*pc, c) is Char),
        ok ==> emitted(old(insts)@, literals, old(classes)@, pts, t as int),
    ensures
        r is Some && ok ==> emitted(final(insts)@, literals, final(classes)@, pts, t + 1),
        r matches Some(x) ==> (x ==> pc.quant != 0) && (ok && pc.quant != 0 ==> x == rep_poss(pts[t as int])),
{
    let ghost ib = insts@;
    let ghost classes0 = classes@;
    proof {
        lemma_possessed_frame(ts, on);
        assert(!lit_at(pts, t as int));
    }
    let mode = if pc.quant != 0 {
        rep_mode_of(pattern, pc, t, on, ungreedy, caseless, Ghost(c), Ghost(ts))
    } else {
        RepeatMode::Greedy
    };
    let poss = pc.quant != 0 && matches!(mode, RepeatMode::Possessive);
    // The greed the program's token has, which `mode` is: read off what
    // follows the repeat when the pattern is a sequence (`ok`), else off
    // the mode itself, for code that is then no program's.
    let ghost g = if !ok {
        mode_greed(mode)
    } else if on && chosen_at(ts, t as int) {
        Greed::Possessive
    } else {
        rep_greed(suffix_greed(pc.suffix), c)
    };
    proof {
        lemma_item_ok(pattern@, j, *pc, c);
        if ok {
            assert(pts[t as int] == piece_tok(*pc, c, g));
            assert(classes@.len() <= t);
        }
    }
    if classes.len() >= SEQ_MAX || !emit_code(pc, mode, caseless, dotall, insts, classes, Ghost(c), Ghost(g)) {
        return None;
    }
    proof {
        if ok {
            assert forall|x: int| 0 <= x < classes@.len() implies plain_class(#[trigger] classes@[x]) by {
                if x < classes0.len() {
                    assert(classes@[x] == classes0[x]);
                }
            }
            lemma_emit_piece(ib, literals, classes0, classes@, pts, t as int);
        }
        if ok && pc.quant != 0 {
            lemma_possessed_frame(ts, on);
        }
    }
    Some(poss)
}

/// The item of a piece read is one the emitter compiles ([`item_ok`]).
proof fn lemma_item_ok<U: CodeUnit>(p: Seq<U>, j: int, pc: Piece, c: u32)
    requires
        read_ok(p, j, pc, c),
    ensures
        item_ok(pc.item, c),
{
    broadcast use vstd::iset::lemma_iset_new;

    if pc.item.digit {
        // The digits are no case pair's.
        let v = ISet::new(|x: u32| bit_set(pc.item.bits, x) != pc.item.negated);
        if pair_set(v) {
            let a = choose|a: u32| letter(a) && !odd_case(a) && #[trigger] pair_of(a) == v;
            assert(pair_of(a).contains(a));
        }
    } else if pc.item.one {
        // A negated class holds 256, which no case pair does.
        let v = ISet::new(|x: u32| bit_set(pc.item.bits, x) != pc.item.negated);
        assert(v.contains(256u32));
        if pair_set(v) {
            let a = choose|a: u32| letter(a) && !odd_case(a) && #[trigger] pair_of(a) == v;
            assert(pair_of(a).contains(256u32));
        }
    } else if pc.item.kind == 2 {
        assert(it_set(pc.item)
            =~= ISet::new(|x: u32| bit_set(pc.item.bits, x) != pc.item.negated));
        assert(it_tok(pc.item, c) == Tok::Class(cls_members(p, j)));
    }
}

/// A piece read that is an item ([`item_at`]) has no `\` among its code
/// units.
proof fn lemma_piece_no_backslash<U: CodeUnit>(p: Seq<U>, j: int, pc: Piece, c: u32)
    requires
        read_ok(p, j, pc, c),
        item_at(p, j),
    ensures
        forall|k: int| j <= k < pc.next ==> (#[trigger] p[k]).spec_value() != 0x5c,
{
    let t = tok_len(p, j);
    assert(!esc_at(p, j) && !dig_at(p, j));
    assert(pc.item.end == j + t);
    assert forall|k: int| j <= k < pc.next implies (#[trigger] p[k]).spec_value() != 0x5c by {
        if k >= j + t {
            if k > j + t {
                assert(suffix_at(p, j));
            } else {
                assert(quant_at(p, j));
            }
        } else if k > j {
            assert(cls_at(p, j));
            lemma_cls_units(p, j, k);
        }
    }
}

/// The units of a class item after its `[` are none of them `\`: an
/// optional `^`, its class characters and ranges, and its `]`.
proof fn lemma_cls_units<U: CodeUnit>(p: Seq<U>, j: int, k: int)
    requires
        cls_at(p, j),
        j < k < j + tok_len(p, j),
    ensures
        p[k].spec_value() != 0x5c,
{
    let f = cls_from(p, j);
    lemma_cls_run(p, f);
    if k < f {
        assert(cls_neg(p, j) && k == j + 1);
    } else if k < f + cls_run(p, f) {
        lemma_cls_run_units(p, f, k);
    }
}

/// The units of a run of class atoms from `i` are class characters and
/// `-`s: none is `\`.
proof fn lemma_cls_run_units<U: CodeUnit>(p: Seq<U>, i: int, k: int)
    requires
        0 <= i <= k < i + cls_run(p, i),
    ensures
        p[k].spec_value() != 0x5c,
    decreases p.len() - i,
{
    lemma_cls_run(p, i);
    assert(i < p.len() && cls_char(p[i].spec_value()));
    cg_pcre2_syntax::subset::lemma_cls_char(p[i].spec_value());
    if cls_range(p, i) {
        cg_pcre2_syntax::subset::lemma_cls_char(p[i + 2].spec_value());
    }
    let a = atom_len(p, i);
    assert(cls_run(p, i) == a + cls_run(p, i + a));
    lemma_cls_run(p, i + a);
    if k >= i + a {
        lemma_cls_run_units(p, i + a, k);
    } else if k > i {
        assert(cls_range(p, i));
    }
}

/// The lead after the first `t` pieces of `ts`: while each continues it
/// (`leading`), their positions; once one does not or the lead is full,
/// the lead of all of them.
#[verifier::opaque]
spec fn lead_inv(ts: Seq<Tok>, t: int, leading: bool, l: Lead) -> bool {
    &&& 0 <= t <= ts.len()
    &&& leading ==> (forall|k: int| 0 <= k < t ==> lead_at(ts, k)) && run_lead(lead_pairs(ts, t), l)
    &&& !leading ==> run_lead(lead_chars(ts), l)
}

/// The empty lead, before any piece is read.
proof fn lemma_lead_start(ts: Seq<Tok>, l: Lead)
    requires
        l.len == 0,
        forall|i: int| 0 <= i < LEAD_MAX ==> #[trigger] l.units@[i] == (0u8, 0u8),
        forall|i: int| 0 <= i < crate::driver::LEAD_CHUNKS ==> #[trigger] l.want@[i] == 0,
        forall|i: int| 0 <= i < crate::driver::LEAD_CHUNKS ==> #[trigger] l.mask@[i] == 0,
        forall|i: int| 0 <= i < crate::driver::LEAD_CHUNKS ==> !(#[trigger] l.wide@[i]),
        !l.behind,
        l.rare == 0,
    ensures
        lead_inv(ts, 0, true, l),
{
    reveal(lead_inv);
    lemma_lead_empty(lead_pairs(ts, 0), l);
    assert(lead_pairs(ts, 0).subrange(0, 0) =~= lead_pairs(ts, 0));
}

/// A lead position of the piece at `t`, pushed onto the lead of the
/// pieces before it, which each continued it.
proof fn lemma_lead_step(ts: Seq<Tok>, t: int, l0: Lead, l1: Lead, pushed: bool)
    requires
        lead_inv(ts, t, true, l0),
        lead_at(ts, t),
        pushed == (l0.len < LEAD_MAX),
        !pushed ==> l1 == l0,
        pushed ==> Lead::pushed(l0, l1, tok_pair(ts[t]).0 as u8, tok_pair(ts[t]).1 as u8),
    ensures
        lead_inv(ts, t + 1, pushed, l1),
{
    reveal(lead_inv);
    lemma_lead_prefix(ts, t);
    assert forall|k: int| 0 <= k < t + 1 implies lead_at(ts, k) by {}
    lemma_lead_prefix(ts, t + 1);
    if pushed {
        let cs = lead_pairs(ts, t + 1);
        assert(cs.subrange(0, t) =~= lead_pairs(ts, t));
        lemma_lead_push(cs, t, l0, l1);
        assert(cs.subrange(0, t + 1) =~= cs);
    } else {
        assert(lead_chars(ts).subrange(0, t) == lead_pairs(ts, t));
        lemma_lead_full(lead_chars(ts), t, l1);
    }
}

/// The run of plain characters from `i` to `j`, the pieces from `t` on,
/// onto the lead: false when it fills, so the lead is whole.
// The run's units are plain characters below 0x80, so `as u8` keeps a
// value.
// The units that fit are written in one pass, with the length kept in a
// local and `wide` cleared once, rather than a `Lead::push` per unit:
// inlined into `engine::compile`, the per-unit push reloads the pattern
// pointer and the lead's length from the stack on every unit. A run of one
// skips the loop's setup.
#[allow(clippy::cast_possible_truncation)]
fn lead_run<U: CodeUnit>(pattern: &[U], i: usize, j: usize, lead: &mut Lead, Ghost(ts): Ghost<Seq<Tok>>, Ghost(t): Ghost<int>) -> (r: bool)
    requires
        i <= j <= pattern@.len(),
        0 <= t,
        t + (j - i) <= ts.len(),
        forall|k: int| t <= k < t + (j - i) ==> #[trigger] ts[k] == Tok::Char(pattern@[i + k - t].spec_value()),
        forall|k: int| i <= k < j ==> (#[trigger] pattern@[k]).spec_value() <= 0x7f,
        lead_inv(ts, t, true, *old(lead)),
    ensures
        lead_inv(ts, t + (j - i), r, *final(lead)),
{
    let n = lead.len;
    if n >= LEAD_MAX {
        proof {
            if i < j {
                assert(ts[t] == Tok::Char(pattern@[i as int].spec_value()));
                lemma_lead_step(ts, t, *lead, *lead, false);
                lemma_lead_whole(ts, t + 1, t + (j - i), *lead);
            }
        }
        return i == j;
    }
    let room = LEAD_MAX - n;
    let m = if j - i < room { j - i } else { room };
    // The lead as pushing the first `x` units one at a time leaves it.
    let ghost mut prev = *lead;
    if m > 0 {
        lead.wide = [false; LEAD_CHUNKS];
        if m == 1 {
            let ch = pattern[i].value() as u8;
            lead.units[n] = (ch, ch);
            proof {
                assert(ts[t] == Tok::Char(pattern@[i as int].spec_value()));
                let next = Lead { len: (n + 1) as usize, ..*lead };
                assert(next.units@ =~= prev.units@.update(prev.len as int, (ch, ch)));
                assert(Lead::pushed(prev, next, ch, ch));
                lemma_lead_step(ts, t, prev, next, true);
                prev = next;
            }
        } else {
            let src = vstd::slice::slice_subrange(pattern, i, i + m);
            let mut x = 0;
            while x < src.len()
                invariant
                    n < LEAD_MAX,
                    m <= room,
                    room == LEAD_MAX - n,
                    m <= j - i,
                    src@ == pattern@.subrange(i as int, i + m),
                    0 <= x <= m,
                    i <= j <= pattern@.len(),
                    0 <= t,
                    t + (j - i) <= ts.len(),
                    forall|k: int| t <= k < t + (j - i) ==> #[trigger] ts[k] == Tok::Char(pattern@[i + k - t].spec_value()),
                    forall|k: int| i <= k < j ==> (#[trigger] pattern@[k]).spec_value() <= 0x7f,
                    lead.len == n,
                    forall|k: int| 0 <= k < LEAD_CHUNKS ==> !(#[trigger] lead.wide@[k]),
                    lead.want == old(lead).want,
                    lead.mask == old(lead).mask,
                    lead.behind == old(lead).behind,
                    lead.rare == old(lead).rare,
                    x == 0 ==> prev == *old(lead) && lead.units == old(lead).units,
                    x > 0 ==> prev == (Lead { len: (n + x) as usize, ..*lead }),
                    lead_inv(ts, t + x, true, prev),
                decreases m - x,
            {
                let ch = src[x].value() as u8;
                lead.units[n + x] = (ch, ch);
                proof {
                    let u = t + x;
                    assert(ts[u] == Tok::Char(pattern@[i + x].spec_value()));
                    let next = Lead { len: (n + x + 1) as usize, ..*lead };
                    assert(next.units@ =~= prev.units@.update(prev.len as int, (ch, ch)));
                    assert(Lead::pushed(prev, next, ch, ch));
                    lemma_lead_step(ts, u, prev, next, true);
                    prev = next;
                }
                x += 1;
            }
        }
        lead.len = n + m;
    }
    proof {
        assert(*lead == prev);
        if !(j - i <= room) {
            let u = t + m;
            assert(ts[u] == Tok::Char(pattern@[i + m].spec_value()));
            lemma_lead_step(ts, u, prev, prev, false);
            lemma_lead_whole(ts, u + 1, t + (j - i), prev);
        }
    }
    j - i <= room
}

/// A whole lead stays whole as more pieces are read.
proof fn lemma_lead_whole(ts: Seq<Tok>, t: int, e: int, l: Lead)
    requires
        lead_inv(ts, t, false, l),
        t <= e <= ts.len(),
    ensures
        lead_inv(ts, e, false, l),
{
    reveal(lead_inv);
}

/// The piece `pc`, the piece at `t` of `ts`, onto the lead: a character
/// written caselessly continues it; any other piece ends it. False once
/// the lead is whole.
// The piece's character is below 0x80, so `as u8` keeps its value.
#[allow(clippy::cast_possible_truncation)]
fn lead_piece(pc: &Piece, lead: &mut Lead, Ghost(ts): Ghost<Seq<Tok>>, Ghost(t): Ghost<int>, Ghost(c): Ghost<u32>) -> (r: bool)
    requires
        0 <= t < ts.len(),
        ts[t] == pc_tok(*pc, c),
        !(ts[t] is Char),
        pc.item.kind <= 2,
        pc.item.kind == 0 ==> pc.item.ch <= 0x7f,
        lead_inv(ts, t, true, *old(lead)),
    ensures
        lead_inv(ts, t + 1, r, *final(lead)),
{
    if pc.quant != 0 || pc.item.kind != 0 {
        proof {
            reveal(lead_inv);
            assert(!lead_at(ts, t));
            lemma_lead_prefix(ts, t);
            assert(lead_chars(ts) =~= lead_pairs(ts, t));
        }
        return false;
    }
    let ghost l0 = *lead;
    proof {
        assert(ts[t] == char_tok(pc.item.ch, c));
        assert(ts[t] == Tok::CharI(pc.item.ch, ascii_flip(pc.item.ch)));
    }
    let pushed = lead.push(pc.item.ch as u8, flip(pc.item.ch) as u8);
    proof {
        lemma_lead_step(ts, t, l0, *lead, pushed);
    }
    pushed
}

/// A lead whose pieces each continued it is the lead of them all.
proof fn lemma_lead_end(ts: Seq<Tok>, leading: bool, l: Lead)
    requires
        lead_inv(ts, ts.len() as int, leading, l),
    ensures
        run_lead(lead_chars(ts), l),
{
    reveal(lead_inv);
    if leading {
        lemma_lead_prefix(ts, ts.len() as int);
        assert(lead_chars(ts) =~= lead_pairs(ts, ts.len() as int));
    }
}

/// The characters the bitmap `bits` holds.
spec fn bset(bits: [u8; 32]) -> ISet<u32> {
    ISet::new(|x: u32| bit_set(bits, x))
}

/// A bitmap that holds the characters `s` holds just them.
proof fn lemma_bset(bits: [u8; 32], s: ISet<u32>)
    requires
        holds(bits, s),
    ensures
        bset(bits) == s,
{
    broadcast use vstd::iset::lemma_iset_new;

    assert(bset(bits) =~= s);
}

/// The start bits after the first `t` pieces of `ts`, under `options`:
/// while each can be skipped (`scanning`), `bits` holds their characters,
/// from which the scan goes on; once a mandatory piece stops the scan
/// (`pending`), `bits` holds the characters up to it, which [`decided`]
/// makes the start bitmap once the pattern is read; and otherwise there
/// is none ([`smap`]).
#[verifier::opaque]
spec fn bits_inv(ts: Seq<Tok>, t: int, options: &CompileOptions, scanning: bool, pending: bool, bits: [u8; 32]) -> bool {
    &&& scanning ==> sopt(options) && sq_items(ts, 0, ISet::empty()) == sq_items(ts, t, bset(bits)) && !pending
    &&& scanning && t == 0 ==> bset(bits) == ISet::<u32>::empty()
    &&& pending ==> sopt(options) && sq_items(ts, 0, ISet::empty()) == (bset(bits), 1u8) && !scanning
    &&& !scanning && !pending ==> smap(ts, options) is None
}

/// Start bits the scan has stopped for stay as they are as more pieces
/// are read.
proof fn lemma_bits_stopped(ts: Seq<Tok>, t: int, e: int, options: &CompileOptions, pending: bool, bits: [u8; 32])
    requires
        bits_inv(ts, t, options, false, pending, bits),
    ensures
        bits_inv(ts, e, options, false, pending, bits),
{
    reveal(bits_inv);
}

/// The start bits before any piece is read: scanning, from no
/// characters, under start-of-match optimization; else none.
proof fn lemma_bits_start(ts: Seq<Tok>, options: &CompileOptions, scanning: bool, bits: [u8; 32])
    requires
        scanning == sopt(options),
        holds(bits, ISet::empty()),
    ensures
        bits_inv(ts, 0, options, scanning, false, bits),
{
    reveal(bits_inv);
    lemma_bset(bits, ISet::empty());
}

/// The start bitmap of the bits `bits` with the scan stopped at a
/// mandatory piece, `sq_items` of the pieces then their characters and
/// 1: the bits unless the study makes them a first code unit or a case
/// pair.
fn decided(bits: &[u8; 32], Ghost(ts): Ghost<Seq<Tok>>, Ghost(options): Ghost<&CompileOptions>) -> (r: Option<[u8; 32]>)
    requires
        sopt(options),
        sq_items(ts, 0, ISet::empty()) == (bset(*bits), 1u8),
    ensures
        bitmap_is(r, None, smap(ts, options)),
{
    proof {
        broadcast use vstd::iset::lemma_iset_new;

        assert(holds(*bits, bset(*bits)));
    }
    if pair_none(bits) {
        Some(*bits)
    } else {
        None
    }
}

/// The run of plain characters from `i`, the piece at `t` (`count`) of
/// `ts` its first, onto the start bits `bits` of the pieces before it,
/// which can each be skipped: a character, mandatory, which stops the
/// scan, the bits then pending (`true`). The first piece a character
/// makes none: the study takes it as the first code unit.
fn run_bits<U: CodeUnit>(
    pattern: &[U],
    i: usize,
    count: usize,
    bits: &mut [u8; 32],
    Ghost(ts): Ghost<Seq<Tok>>,
    Ghost(options): Ghost<&CompileOptions>,
) -> (r: bool)
    requires
        i < pattern@.len(),
        count < ts.len(),
        ts[count as int] == Tok::Char(pattern@[i as int].spec_value()),
        pattern@[i as int].spec_value() <= 0x7f,
        bits_inv(ts, count as int, options, true, false, *old(bits)),
    ensures
        bits_inv(ts, count + 1, options, false, r, *final(bits)),
{
    let v = pattern[i].value();
    let ghost t = count as int;
    let ghost b = bset(*bits);
    proof {
        reveal(bits_inv);
        assert(sq_items(ts, t, b) == (b.union(tset(ts[t])), 1u8));
    }
    if count == 0 {
        proof {
            assert(0u32 & 8u32 == 0) by (bit_vector);
            assert(char_tok(v, 0) == Tok::Char(v));
            crate::analysis::study::bits::lemma_char_first(ts, v, 0);
        }
        return false;
    }
    let ghost b0 = *bits;
    crate::compile::set_bits(bits, v, v);
    proof {
        broadcast use vstd::iset::lemma_iset_new;

        assert forall|x: u32| #[trigger] bit_set(*bits, x) <==> b.union(tset(ts[t])).contains(x) by {
            assert(bit_set(b0, x) <==> b.contains(x));
            if x >= 256 {
                assert(!bit_set(*bits, x) && !bit_set(b0, x));
            }
        }
        lemma_bset(*bits, b.union(tset(ts[t])));
    }
    true
}

/// The piece `pc`, the piece at `t` (`count`) of `ts`, onto the start
/// bits `bits` of the pieces before it, which can each be skipped:
/// whether the scan goes on past it, and whether it stops there with the
/// bits pending. The first piece a character makes none, as in
/// [`run_bits`].
fn piece_bits(
    pc: &Piece,
    count: usize,
    caseless: bool,
    bits: &mut [u8; 32],
    Ghost(ts): Ghost<Seq<Tok>>,
    Ghost(c): Ghost<u32>,
    Ghost(options): Ghost<&CompileOptions>,
) -> (r: (bool, bool))
    requires
        count < ts.len(),
        ts[count as int] == pc_tok(*pc, c),
        pc.item.kind <= 2,
        pc.item.kind == 0 ==> pc.item.ch <= 0x7f,
        pc.item.one ==> pc.item.kind == 2 && pc.item.negated,
        pc.quant != 0 ==> quant_unit(pc.quant),
        caseless == (c & opt::CASELESS != 0),
        bits_inv(ts, count as int, options, true, false, *old(bits)),
    ensures
        bits_inv(ts, count + 1, options, r.0, r.1, *final(bits)),
        r.0 ==> !r.1,
{
    let ghost t = count as int;
    let ghost b = bset(*bits);
    proof {
        reveal(bits_inv);
        broadcast use vstd::iset::lemma_iset_new;

        assert(holds(*bits, b));
    }
    if count == 0 && pc.quant == 0 && pc.item.kind == 0 {
        proof {
            assert(ts[0] == char_tok(pc.item.ch, c));
            crate::analysis::study::bits::lemma_char_first(ts, pc.item.ch, c);
        }
        return (false, false);
    }
    let (fail, mask, next) = piece_desc(pc, caseless, Ghost(c));
    proof {
        assert(el_desc(0, fail, mask, next, GTok::P(ts[t])));
    }
    if fail {
        proof {
            assert(sq_items(ts, t, b) == (b, 2u8));
        }
        return (false, false);
    }
    let ghost b0 = *bits;
    if count == 0 {
        // No bits before the first piece: its own are all of them.
        *bits = mask;
        proof {
            assert(b.union(tset(ts[t])) =~= tset(ts[t]));
        }
    } else {
        or_bits(bits, &mask);
        proof {
            crate::analysis::study::bits::lemma_holds_union(b0, mask, *bits, b, tset(ts[t]));
        }
    }
    proof {
        lemma_bset(*bits, b.union(tset(ts[t])));
    }
    if next {
        proof {
            assert(sq_items(ts, t, b) == sq_items(ts, t + 1, b.union(tset(ts[t]))));
        }
        return (true, false);
    }
    proof {
        assert(sq_items(ts, t, b) == (b.union(tset(ts[t])), 1u8));
    }
    (false, true)
}

/// The start bitmap once every piece is read: the pending bits'
/// ([`decided`]), else none (the pieces can each be skipped, or the scan
/// gave up, or a character came first).
fn bits_end(
    Ghost(scanning): Ghost<bool>,
    pending: bool,
    bits: &[u8; 32],
    Ghost(ts): Ghost<Seq<Tok>>,
    Ghost(options): Ghost<&CompileOptions>,
) -> (r: Option<[u8; 32]>)
    requires
        bits_inv(ts, ts.len() as int, options, scanning, pending, *bits),
    ensures
        bitmap_is(r, None, smap(ts, options)),
{
    proof {
        reveal(bits_inv);
    }
    if pending {
        return decided(bits, Ghost(ts), Ghost(options));
    }
    proof {
        if scanning {
            assert(sq_items(ts, ts.len() as int, bset(*bits)) == (bset(*bits), 0u8));
        }
    }
    None
}

/// The run of plain characters from `i` to `j`, the pieces from `count`
/// on, onto the lead (while `leading`) and the start bits (while
/// `scanning`, then `pending`).
// Inlined, as `note_piece`: split out of `compile` for its proof, out of
// line each costs a declined pattern's compile about 1% of its
// instructions.
#[inline(always)]
#[allow(clippy::too_many_arguments)]
fn note_run<U: CodeUnit>(
    pattern: &[U],
    i: usize,
    j: usize,
    count: usize,
    lead: &mut Lead,
    leading: &mut bool,
    bits: &mut [u8; 32],
    scanning: &mut bool,
    pending: &mut bool,
    Ghost(ts): Ghost<Seq<Tok>>,
    Ghost(options): Ghost<&CompileOptions>,
)
    requires
        i <= j <= pattern@.len(),
        count + (j - i) <= ts.len(),
        forall|k: int| count <= k < count + (j - i) ==> #[trigger] ts[k] == Tok::Char(pattern@[i + k - count].spec_value()),
        forall|k: int| i <= k < j ==> (#[trigger] pattern@[k]).spec_value() <= 0x7f,
        lead_inv(ts, count as int, *old(leading), *old(lead)),
        bits_inv(ts, count as int, options, *old(scanning), *old(pending), *old(bits)),
        *old(scanning) ==> !*old(pending),
    ensures
        lead_inv(ts, count + (j - i), *final(leading), *final(lead)),
        bits_inv(ts, count + (j - i), options, *final(scanning), *final(pending), *final(bits)),
        *final(scanning) ==> !*final(pending),
{
    let ghost e = count + (j - i);
    if *leading && j > i {
        *leading = lead_run(pattern, i, j, lead, Ghost(ts), Ghost(count as int));
    } else {
        proof {
            if !*leading {
                lemma_lead_whole(ts, count as int, e, *lead);
            }
        }
    }
    if *scanning && j > i {
        // A character, which no repeat follows: it stops the scan.
        *scanning = false;
        *pending = run_bits(pattern, i, count, bits, Ghost(ts), Ghost(options));
        proof {
            lemma_bits_stopped(ts, count + 1, e, options, *pending, *bits);
        }
    } else {
        proof {
            if !*scanning {
                lemma_bits_stopped(ts, count as int, e, options, *pending, *bits);
            }
        }
    }
}

/// The piece `pc`, the piece at `count` of `ts`, onto the lead (while
/// `leading`) and the start bits (while `scanning`, then `pending`).
#[inline(always)]
#[allow(clippy::too_many_arguments)]
fn note_piece(
    pc: &Piece,
    count: usize,
    caseless: bool,
    lead: &mut Lead,
    leading: &mut bool,
    bits: &mut [u8; 32],
    scanning: &mut bool,
    pending: &mut bool,
    Ghost(ts): Ghost<Seq<Tok>>,
    Ghost(c): Ghost<u32>,
    Ghost(options): Ghost<&CompileOptions>,
)
    requires
        count < ts.len(),
        ts[count as int] == pc_tok(*pc, c),
        !(ts[count as int] is Char),
        pc.item.kind <= 2,
        pc.item.kind == 0 ==> pc.item.ch <= 0x7f,
        pc.item.one ==> pc.item.kind == 2 && pc.item.negated,
        pc.quant != 0 ==> quant_unit(pc.quant),
        caseless == (c & opt::CASELESS != 0),
        lead_inv(ts, count as int, *old(leading), *old(lead)),
        bits_inv(ts, count as int, options, *old(scanning), *old(pending), *old(bits)),
        *old(scanning) ==> !*old(pending),
    ensures
        lead_inv(ts, count + 1, *final(leading), *final(lead)),
        bits_inv(ts, count + 1, options, *final(scanning), *final(pending), *final(bits)),
        *final(scanning) ==> !*final(pending),
{
    if *leading {
        *leading = lead_piece(pc, lead, Ghost(ts), Ghost(count as int), Ghost(c));
    } else {
        proof {
            lemma_lead_whole(ts, count as int, count + 1, *lead);
        }
    }
    if *scanning {
        let (more, stop) = piece_bits(pc, count, caseless, bits, Ghost(ts), Ghost(c), Ghost(options));
        *scanning = more;
        *pending = stop;
    } else {
        proof {
            lemma_bits_stopped(ts, count as int, count + 1, options, *pending, *bits);
        }
    }
}

/// No unit of `p` before `i` is a `\`, nor, when `caseless`, a `[`: the
/// units [`compile`]'s loop has read.
#[verifier::opaque]
spec fn read_clean<U: CodeUnit>(p: Seq<U>, i: int, caseless: bool) -> bool {
    &&& forall|k: int| 0 <= k < i ==> (#[trigger] p[k]).spec_value() != 0x5c
    &&& caseless ==> forall|k: int| 0 <= k < i ==> (#[trigger] p[k]).spec_value() != 0x5b
}

/// More units read, none a `\` nor, when `caseless`, a `[`.
proof fn lemma_clean_more<U: CodeUnit>(p: Seq<U>, i: int, j: int, caseless: bool)
    requires
        read_clean(p, i, caseless),
        0 <= i <= j,
        forall|k: int| i <= k < j ==> (#[trigger] p[k]).spec_value() != 0x5c,
        caseless ==> forall|k: int| i <= k < j ==> (#[trigger] p[k]).spec_value() != 0x5b,
    ensures
        read_clean(p, j, caseless),
{
    reveal(read_clean);
}

/// The piece `pc` read at `j`, just after a run of plain characters,
/// token `tj` of `ts`: its token and the tokens after it, no plain
/// character's, a repeat's when it is repeated, and the pieces from it
/// a sequence just when the pieces after it are.
proof fn lemma_piece_step<U: CodeUnit>(
    p: Seq<U>,
    j: int,
    c: u32,
    caseless: bool,
    ts: Seq<Tok>,
    tj: int,
    pc: Piece,
    on: bool,
    pts: Seq<Tok>,
)
    requires
        0 <= j < p.len(),
        0 <= tj <= ts.len(),
        pat_rtoks(p, j, c) == ts.subrange(tj, ts.len() as int),
        read_ok(p, j, pc, c),
        item_at(p, j),
        caseless == (c & opt::CASELESS != 0),
        !(p[j].spec_value() <= 0x7f && plain(p[j].spec_value() as u8) && !quant_at(p, j) && !caseless),
        pts == possessed(ts, on),
    ensures
        tj < ts.len(),
        ts[tj] == pat_rtok(p, j, c),
        pat_rtoks(p, pc.next as int, c) == ts.subrange(tj + 1, ts.len() as int),
        !(pc_tok(pc, c) is Char),
        !lit_at(pts, tj),
        rseq_from(p, j) == rseq_from(p, pc.next as int),
        pc.quant != 0 ==> toks_rep(ts),
{
    lemma_rtoks_next(p, j, c, ts, tj);
    assert(!(pc_tok(pc, c) is Char));
    lemma_possessed_frame(ts, on);
    assert(!lit_at(pts, tj));
    assert(rseq_from(p, j) == rseq_from(p, pc.next as int));
    if pc.quant != 0 {
        assert(ts[tj] is Rep);
    }
}

/// A run of plain characters read: none is a `\` or a `[`.
proof fn lemma_run_clean<U: CodeUnit>(p: Seq<U>, i: int, j: int, caseless: bool)
    requires
        read_clean(p, i, caseless),
        0 <= i <= j,
        forall|k: int| i <= k < j ==> (#[trigger] p[k]).spec_value() <= 0x7f && plain(p[k].spec_value() as u8),
    ensures
        read_clean(p, j, caseless),
{
    assert forall|k: int| i <= k < j implies (#[trigger] p[k]).spec_value() != 0x5c && p[k].spec_value() != 0x5b by {
        assert(plain(p[k].spec_value() as u8));
    }
    lemma_clean_more(p, i, j, caseless);
}

/// A piece read that is an item, and no class when `caseless`: none of
/// its units is a `\`, nor then a `[`.
proof fn lemma_piece_clean<U: CodeUnit>(p: Seq<U>, j: int, pc: Piece, c: u32, caseless: bool)
    requires
        read_clean(p, j, caseless),
        read_ok(p, j, pc, c),
        item_at(p, j),
        caseless ==> pc.item.kind != 2,
    ensures
        read_clean(p, pc.next as int, caseless),
{
    lemma_piece_no_backslash(p, j, pc, c);
    if caseless {
        lemma_piece_no_bracket(p, j, pc, c);
    }
    lemma_clean_more(p, j, pc.next as int, caseless);
}

/// The option bits `(?i)` leaves as they were, and the one it sets
/// (`pre_opts`: `CASELESS`, 8).
proof fn lemma_pre_bits(o: u32)
    ensures
        (o | 8) & 0x0008_0000 == 0 <== o & 0x0008_0000 == 0,
        (o | 8) & 0x0400_0000 == 0 <== o & 0x0400_0000 == 0,
        (o | 8) & 0x80 == 0 <== o & 0x80 == 0,
        (o | 8) & 0x0100_0000 == 0 <== o & 0x0100_0000 == 0,
        (o | 8) & 4 == 0 <== o & 4 == 0,
        (o | 8) & 0x0200_0000 == 0 <== o & 0x0200_0000 == 0,
        (o | 8) & 0x0800_0000 == 0 <== o & 0x0800_0000 == 0,
        (o | 8) & 0x0002_0000 == o & 0x0002_0000,
        (o | 8) & 0x20 == o & 0x20,
        (o | 8) & 0x0004_0000 == o & 0x0004_0000,
        (o | 8) & 8 != 0,
{
    assert((o | 8) & 0x0008_0000 == 0 <== o & 0x0008_0000 == 0) by (bit_vector);
    assert((o | 8) & 0x0400_0000 == 0 <== o & 0x0400_0000 == 0) by (bit_vector);
    assert((o | 8) & 0x80 == 0 <== o & 0x80 == 0) by (bit_vector);
    assert((o | 8) & 0x0100_0000 == 0 <== o & 0x0100_0000 == 0) by (bit_vector);
    assert((o | 8) & 4 == 0 <== o & 4 == 0) by (bit_vector);
    assert((o | 8) & 0x0200_0000 == 0 <== o & 0x0200_0000 == 0) by (bit_vector);
    assert((o | 8) & 0x0800_0000 == 0 <== o & 0x0800_0000 == 0) by (bit_vector);
    assert((o | 8) & 0x0002_0000 == o & 0x0002_0000) by (bit_vector);
    assert((o | 8) & 0x20 == o & 0x20) by (bit_vector);
    assert((o | 8) & 0x0004_0000 == o & 0x0004_0000) by (bit_vector);
    assert((o | 8) & 8 != 0) by (bit_vector);
}

/// The units before the first piece: none, or a `(?i)`.
proof fn lemma_clean_start<U: CodeUnit>(p: Seq<U>, caseless: bool)
    ensures
        read_clean(p, pre_len(p), caseless),
{
    reveal(read_clean);
}

/// A pattern read through with no `\` has no `\d`, and with no `[`, no
/// class.
proof fn lemma_clean_end<U: CodeUnit>(p: Seq<U>, caseless: bool)
    requires
        read_clean(p, p.len() as int, caseless),
    ensures
        no_dig(p),
        caseless ==> no_class(p),
{
    reveal(read_clean);
    assert forall|i: int| !#[trigger] dig_at(p, i) by {
        if dig_at(p, i) {
            assert(p[i].spec_value() == 0x5c);
        }
    }
}

/// The direct emit of `pattern` under `options`, with `tables` for the
/// program: `Some` only for a sequence of pieces, each a plain character,
/// `.` or a class item, repeated by `*`, `+` or `?` or not, after a
/// `(?i)` or not, in the 8-bit library, with fewer than [`POSSESS_MAX`]
/// pieces if one is repeated; with the program, its lead ([`run_lead`]
/// of [`lead_chars`]) and its start bitmap ([`smap`]). A pattern it
/// cannot allocate is `None` too, so the IR path reports
/// `ERROR_HEAP_FAILED`.
///
/// One pass: each piece is read where it is emitted, and the pattern is
/// declined in the loop, at a unit that starts no piece (a `\` among
/// them, so no `\d`), a class written caselessly, or the piece that
/// takes a sequence with a repeat to `POSSESS_MAX`. The lead and the
/// start bits are taken as the pieces are read, up to the first piece
/// that ends each. The only other read is a repeat's lookahead
/// ([`walk`]). What it emits is the program's once the loop has read the
/// whole pattern, so the proof carries it under `ok` (the pattern is a
/// sequence of pieces within the bound), which the end of the loop
/// discharges.
#[cfg(any(test, verus_keep_ghost))]
pub(crate) fn compile<U: CodeUnit>(pattern: &[U], options: &CompileOptions, tables: Tables) -> (r: Option<
    (Program<U>, Lead, Option<[u8; 32]>),
>)
    ensures
        r matches Some((p, l, b)) ==> {
            &&& rseq_pattern(pattern@)
            &&& seq_options(pre_opts(pattern@, options.options), options.extra_options & !CG_PCRE2_EXTRA_NO_LINEAR)
            &&& direct_program(&p, direct_toks(pattern@, options), options, tables)
            &&& seq_checks(options.options, options.extra_options & !CG_PCRE2_EXTRA_NO_LINEAR, options.newline)
            &&& pattern@.len() <= options.max_pattern_length
            &&& pattern@.len() < SEQ_MAX
            &&& U::WIDTH == Width::W8
            &&& rep_bound(pat_otoks(pattern@, options.options))
            &&& case_ok(pattern@, pre_opts(pattern@, options.options))
            &&& run_lead(lead_chars(pat_otoks(pattern@, options.options)), l)
            &&& bitmap_is(b, None, smap(pat_otoks(pattern@, options.options), options))
        },
{
    let (prog, lead, bitmap, _) = compile_possess(pattern, options, tables)?;
    Some((prog, lead, bitmap))
}

/// [`compile`], with which of the sequence's repeats are possessive
/// ([`Mask`], [`mask_is`]), for its tier-up, which then need not decide
/// them again on the IR.
#[allow(clippy::type_complexity)]
pub(crate) fn compile_possess<U: CodeUnit>(pattern: &[U], options: &CompileOptions, tables: Tables) -> (r: Option<
    (Program<U>, Lead, Option<[u8; 32]>, Mask),
>)
    ensures
        r matches Some((_, _, _, m)) ==> mask_is(direct_toks(pattern@, options), m),
        r matches Some((p, l, b, _)) ==> {
            &&& rseq_pattern(pattern@)
            &&& seq_options(pre_opts(pattern@, options.options), options.extra_options & !CG_PCRE2_EXTRA_NO_LINEAR)
            &&& direct_program(&p, direct_toks(pattern@, options), options, tables)
            &&& seq_checks(options.options, options.extra_options & !CG_PCRE2_EXTRA_NO_LINEAR, options.newline)
            &&& pattern@.len() <= options.max_pattern_length
            &&& pattern@.len() < SEQ_MAX
            &&& U::WIDTH == Width::W8
            &&& rep_bound(pat_otoks(pattern@, options.options))
            &&& case_ok(pattern@, pre_opts(pattern@, options.options))
            &&& run_lead(lead_chars(pat_otoks(pattern@, options.options)), l)
            &&& bitmap_is(b, None, smap(pat_otoks(pattern@, options.options), options))
        },
{
    if U::WIDTH != Width::W8 || !takes_options(options) || !passes_checks(options) || pattern.len() > options.max_pattern_length
        || pattern.len() >= SEQ_MAX
    {
        return None;
    }
    // A `(?i)` makes the pieces caseless, which needs UCP off as the
    // option does.
    let pre = has_pre(pattern);
    if pre && options.options & UCP != 0 {
        return None;
    }
    let from: usize = if pre { 4 } else { 0 };
    let ghost c = pre_opts(pattern@, options.options);
    proof {
        lemma_pre_bits(options.options);
        assert(pre_len(pattern@) == from as int);
    }
    let caseless = pre || options.options & opt::CASELESS != 0;
    let newline = Newline::from_pcre2(options.newline)?;
    // The first unit the loop reads, when it starts no item, declines
    // the pattern before the lead and the start bits are set up.
    if from < pattern.len() && !starts_item(pattern[from].value()) {
        return None;
    }
    let (insts, literals, classes, lead, bitmap, possess) = read_pieces(pattern, from, caseless, options, Ghost(c))?;
    let ghost ts = pat_rtoks(pattern@, from as int, c);
    proof {
        lemma_possessed_frame(ts, possess_opts(options));
    }
    let prog = seal(insts, literals, classes, options, tables, newline, Ghost(possessed(ts, possess_opts(options))))?;
    Some((prog, lead, bitmap, possess))
}

/// The piece `pc` read at `j`, the piece at `t` of `ts`: emitted
/// ([`emit_piece`]), and taken onto the lead and the start bits
/// ([`note_piece`]): `Some` with whether it is a possessive repeat
/// ([`emit_piece`]), `None` when it cannot allocate. Its units are no `\`,
/// nor a `[` when `caseless`.
// Inlined: split out of `read_pieces` for its proof.
#[inline(always)]
#[allow(clippy::too_many_arguments)]
fn take_piece<U: CodeUnit>(
    pattern: &[U],
    pc: &Piece,
    t: usize,
    on: bool,
    ungreedy: bool,
    caseless: bool,
    dotall: bool,
    insts: &mut Vec<Inst>,
    Ghost(literals): Ghost<Seq<Vec<U>>>,
    classes: &mut Vec<Class>,
    lead: &mut Lead,
    leading: &mut bool,
    bits: &mut [u8; 32],
    scanning: &mut bool,
    pending: &mut bool,
    Ghost(c): Ghost<u32>,
    Ghost(j): Ghost<int>,
    Ghost(ts): Ghost<Seq<Tok>>,
    Ghost(pts): Ghost<Seq<Tok>>,
    Ghost(ok): Ghost<bool>,
    Ghost(options): Ghost<&CompileOptions>,
) -> (r: Option<bool>)
    requires
        pattern@.len() < SEQ_MAX,
        read_ok(pattern@, j, *pc, c),
        item_at(pattern@, j),
        caseless ==> pc.item.kind != 2,
        read_clean(pattern@, j, caseless),
        ok ==> rseq_from(pattern@, pc.next as int),
        ok && pc.quant != 0 ==> ts.len() < POSSESS_MAX,
        t < ts.len(),
        ts.len() <= pattern@.len(),
        ts[t as int] == pat_rtok(pattern@, j, c),
        pat_rtoks(pattern@, pc.next as int, c) == ts.subrange(t + 1, ts.len() as int),
        ungreedy == (c & opt::UNGREEDY != 0),
        caseless == (c & opt::CASELESS != 0),
        dotall == (c & opt::DOTALL != 0),
        pts == possessed(ts, on),
        !(pc_tok(*pc, c) is Char),
        ok ==> emitted(old(insts)@, literals, old(classes)@, pts, t as int),
        lead_inv(ts, t as int, *old(leading), *old(lead)),
        bits_inv(ts, t as int, options, *old(scanning), *old(pending), *old(bits)),
        *old(scanning) ==> !*old(pending),
    ensures
        r is Some && ok ==> emitted(final(insts)@, literals, final(classes)@, pts, t + 1),
        r matches Some(x) ==> (x ==> pc.quant != 0) && (ok && pc.quant != 0 ==> x == rep_poss(pts[t as int])),
        r is Some ==> lead_inv(ts, t + 1, *final(leading), *final(lead)),
        r is Some ==> bits_inv(ts, t + 1, options, *final(scanning), *final(pending), *final(bits)),
        r is Some ==> (*final(scanning) ==> !*final(pending)),
        read_clean(pattern@, pc.next as int, caseless),
{
    proof {
        lemma_piece_clean(pattern@, j, *pc, c, caseless);
    }
    let poss = emit_piece(pattern, pc, t, on, ungreedy, caseless, dotall, insts, Ghost(literals), classes, Ghost(c), Ghost(j), Ghost(ts), Ghost(pts), Ghost(ok))?;
    note_piece(pc, t, caseless, lead, leading, bits, scanning, pending, Ghost(ts), Ghost(c), Ghost(options));
    Some(poss)
}

/// The piece at `t` of `pts` taken onto the possessive mask
/// ([`mask_upto`]): a repeat (`rep`) takes the next bit, set when it is
/// possessive (`poss`), and the 65th repeat makes the mask `over`.
// Inlined: split out of `read_pieces` for its proof.
#[inline(always)]
#[allow(clippy::too_many_arguments)]
fn note_mask(
    rep: bool,
    poss: bool,
    mask: &mut u64,
    reps: &mut u32,
    over: &mut bool,
    Ghost(pts): Ghost<Seq<Tok>>,
    Ghost(t): Ghost<int>,
    Ghost(ok): Ghost<bool>,
)
    requires
        0 <= t < pts.len(),
        poss ==> rep,
        ok ==> (pts[t] is Rep) == rep,
        ok && rep ==> poss == rep_poss(pts[t]),
        *old(reps) <= 64,
        !*old(over) ==> forall|b: int| *old(reps) <= b < 64 ==> !bit(*old(mask), b),
        ok && !*old(over) ==> *old(reps) == reps_before(pts, t) && mask_upto(pts, t, *old(mask)),
    ensures
        *final(reps) <= 64,
        !*final(over) ==> forall|b: int| *final(reps) <= b < 64 ==> !bit(*final(mask), b),
        ok && !*final(over) ==> *final(reps) == reps_before(pts, t + 1) && mask_upto(pts, t + 1, *final(mask)),
{
    let ghost mask0 = *mask;
    let ghost reps0 = *reps as int;
    if rep {
        if *reps == 64 {
            *over = true;
        } else {
            if poss {
                *mask |= 1u64 << *reps;
            }
            *reps += 1;
        }
    }
    proof {
        let mask = *mask;
        let reps = *reps;
        if !*over {
            assert forall|b: int| reps <= b < 64 implies !bit(mask, b) by {
                if rep && poss {
                    lemma_bit_set(mask0, (reps - 1) as u64, b as u64);
                    assert(!bit(mask0, b));
                } else if rep {
                    assert(!bit(mask0, b));
                }
            }
        }
        if ok && !*over {
            assert(reps_before(pts, t + 1) == reps_before(pts, t) + if pts[t] is Rep { 1int } else { 0int });
            assert forall|k: int| 0 <= k < t + 1 && #[trigger] pts[k] is Rep implies reps_before(pts, k) < 64 && bit(mask, reps_before(pts, k))
                == rep_poss(pts[k]) by {
                lemma_reps_nonneg(pts, k);
                if k < t {
                    lemma_reps_before_mono(pts, k, t);
                    assert(reps_before(pts, k) < reps0);
                    if rep && poss {
                        assert(reps0 < 64);
                        lemma_bit_set(mask0, (reps - 1) as u64, reps_before(pts, k) as u64);
                    }
                } else if poss {
                    lemma_bit_set(mask0, (reps - 1) as u64, reps_before(pts, k) as u64);
                } else {
                    assert(reps_before(pts, k) == reps0);
                    assert(!bit(mask0, reps0));
                }
            }
        }
    }
}

/// [`compile`]'s loop: the pieces of `pattern` from `from` on (after its
/// `(?i)`, if any), each read where it is emitted, with the lead and the
/// start bitmap; `None` at the first unit no sequence has, a class
/// written caselessly, the piece that brings a sequence with a repeat to
/// [`POSSESS_MAX`], or for want of memory. What it emits is every
/// piece's code ([`emitted`]) once the whole pattern is read, and the
/// mask is its possessive repeats ([`mask_is`]).
#[allow(clippy::type_complexity)]
#[verifier::spinoff_prover]
fn read_pieces<U: CodeUnit>(
    pattern: &[U],
    from: usize,
    caseless: bool,
    options: &CompileOptions,
    Ghost(c): Ghost<u32>,
) -> (r: Option<(Vec<Inst>, Vec<Vec<U>>, Vec<Class>, Lead, Option<[u8; 32]>, Mask)>)
    requires
        pattern@.len() < SEQ_MAX,
        from as int == pre_len(pattern@),
        c == pre_opts(pattern@, options.options),
        caseless == (c & opt::CASELESS != 0),
        (c & opt::DOTALL != 0) == (options.options & opt::DOTALL != 0),
        (c & opt::UNGREEDY != 0) == (options.options & opt::UNGREEDY != 0),
    ensures
        r matches Some((insts, literals, classes, l, b, m)) ==> {
            let ts = pat_rtoks(pattern@, from as int, c);
            &&& rseq_pattern(pattern@)
            &&& rep_bound(ts)
            &&& emitted(insts@, literals@, classes@, possessed(ts, possess_opts(options)), ts.len() as int)
            &&& mask_is(possessed(ts, possess_opts(options)), m)
            &&& run_lead(lead_chars(ts), l)
            &&& bitmap_is(b, None, smap(ts, options))
            &&& no_dig(pattern@)
            &&& caseless ==> no_class(pattern@)
        },
{
    // A sequence has no escape: its pieces are read by `read_piece`.
    hide(hex_at);
    let n = pattern.len();
    let ghost ts = pat_rtoks(pattern@, from as int, c);
    let ghost ok = rseq_pattern(pattern@) && rep_bound(ts);
    proof {
        lemma_pat_rtoks_len(pattern@, from as int, c);
    }
    let on =options.options & NO_AUTO_POSSESS == 0 && options.optimization_flags & OPTIM_AUTO_POSSESS != 0;
    let ungreedy = options.options & opt::UNGREEDY != 0;
    let dotall = options.options & opt::DOTALL != 0;
    let ghost pts = possessed(ts, on);
    proof {
        lemma_possessed_frame(ts, on);
    }
    let mut insts: Vec<Inst> = Vec::new();
    let mut literals: Vec<Vec<U>> = Vec::new();
    let mut classes: Vec<Class> = Vec::new();
    let mut i: usize = from;
    let ghost mut t: int = 0;
    // The pieces read: how many, and whether one is repeated.
    let mut count: usize = 0;
    let mut rep = false;
    // The possessive repeats so far ([`mask_upto`]), how many repeats, and
    // whether there are more than 64.
    let mut mask: u64 = 0;
    let mut reps: u32 = 0;
    let mut over = false;
    // The lead, while every piece read is a character written alone
    // (`leading`).
    let mut lead = Lead::empty();
    let mut leading = true;
    // The start bits, while every piece read can be skipped (`scanning`),
    // and once a mandatory piece stops them (`pending`): `bits` their
    // characters, made the start bitmap once the pattern is read.
    let mut scanning = options.optimization_flags & OPTIM_START_OPTIMIZE != 0 && options.options & NO_START_OPTIMIZE == 0;
    let mut pending = false;
    let mut bits = zero_bits();
    proof {
        assert forall|b: int| 0 <= b < 64 implies !bit(0u64, b) by {
            lemma_bit_zero(b as u64);
        }
        assert(insts@ + seq_code(pts, 0, 0, 0) =~= seq_code(pts, 0, 0, 0));
        assert(values_of(literals@) + seq_lits(pts, 0) =~= seq_lits(pts, 0));
        assert(class_sets(classes@) + seq_classes(pts, 0) =~= seq_classes(pts, 0));
        assert(ts.subrange(0, ts.len() as int) =~= ts);
        lemma_lead_start(ts, lead);
        lemma_bits_start(ts, options, scanning, bits);
        lemma_clean_start(pattern@, caseless);
    }
    while i < n
        invariant
            n == pattern@.len(),
            n < SEQ_MAX,
            i <= n,
            c == pre_opts(pattern@, options.options),
            ts == pat_rtoks(pattern@, from as int, c),
            ts.len() <= n,
            pts == possessed(ts, on),
            pts.len() == ts.len(),
            forall|k: int| 0 <= k < ts.len() && !(ts[k] is Rep) ==> #[trigger] pts[k] == ts[k],
            dotall == (c & opt::DOTALL != 0),
            ungreedy == (c & opt::UNGREEDY != 0),
            caseless == (c & opt::CASELESS != 0),
            on == possess_opts(options),
            ok == (rseq_pattern(pattern@) && rep_bound(ts)),
            from as int == pre_len(pattern@),
            from <= i,
            rseq_pattern(pattern@) == rseq_from(pattern@, i as int),
            0 <= t <= ts.len(),
            pat_rtoks(pattern@, i as int, c) == ts.subrange(t, ts.len() as int),
            count as int == t,
            rep == rep_upto(ts, t),
            !(rep && count >= POSSESS_MAX),
            read_clean(pattern@, i as int, caseless),
            ok ==> emitted(insts@, literals@, classes@, pts, t),
            reps <= 64,
            !over ==> forall|b: int| reps <= b < 64 ==> !bit(mask, b),
            ok && !over ==> reps == reps_before(pts, t) && mask_upto(pts, t, mask),
            lead_inv(ts, t, leading, lead),
            bits_inv(ts, t, options, scanning, pending, bits),
            scanning ==> !pending,
        decreases n - i,
    {
        let j = plain_run(pattern, i, caseless, Ghost(c), Ghost(ts), Ghost(t));
        let ghost tj = t + (j - i);
        note_run(pattern, i, j, count, &mut lead, &mut leading, &mut bits, &mut scanning, &mut pending, Ghost(ts), Ghost(options));
        let pco = if j < n {
            // A unit that starts no piece, a `\` among them: no sequence.
            let pc = read_piece(pattern, j, false, Ghost(c))?;
            // A pattern written caselessly has no class (`case_ok`).
            if caseless && pc.item.kind == 2 {
                return None;
            }
            Some(pc)
        } else {
            None
        };
        proof {
            assert forall|k: int| t <= k < tj implies #[trigger] pts[k] == Tok::Char(pattern@[i + k - t].spec_value()) by {}
            lemma_rep_upto(ts, t, tj);
            lemma_run_clean(pattern@, i as int, j as int, caseless);
            if j < n {
                lemma_rtoks_next(pattern@, j as int, c, ts, tj);
                let pc = pco->Some_0;
                assert(!(pc_tok(pc, c) is Char));
                lemma_possessed_frame(ts, on);
                assert(!lit_at(pts, tj));
                assert(rseq_from(pattern@, j as int) == rseq_from(pattern@, pc.next as int));
                if ok && pc.quant != 0 {
                    assert(ts[tj] is Rep);
                    assert(toks_rep(ts));
                }
            } else {
                assert(pat_rtoks(pattern@, j as int, c) =~= Seq::<Tok>::empty());
                assert(tj == ts.len());
            }
        }
        if !emit_run(pattern, i, j, &mut insts, &mut literals, Ghost(classes@), Ghost(pts), Ghost(t), Ghost(ok)) {
            return None;
        }
        count += j - i;
        proof {
            if ok {
                assert forall|k: int| t <= k < tj implies !(#[trigger] pts[k] is Rep) by {
                    assert(pts[k] == Tok::Char(pattern@[i + k - t].spec_value()));
                }
                lemma_reps_run(pts, t, tj, mask);
            }
            t = tj;
        }
        if let Some(pc) = pco {
            let poss = take_piece(
                pattern,
                &pc,
                count,
                on,
                ungreedy,
                caseless,
                dotall,
                &mut insts,
                Ghost(literals@),
                &mut classes,
                &mut lead,
                &mut leading,
                &mut bits,
                &mut scanning,
                &mut pending,
                Ghost(c),
                Ghost(j as int),
                Ghost(ts),
                Ghost(pts),
                Ghost(ok),
                Ghost(options),
            )?;
            proof {
                if ok {
                    assert(ts[t] == pc_tok(pc, c));
                    assert((pts[t] is Rep) == (pc.quant != 0));
                }
            }
            note_mask(pc.quant != 0, poss, &mut mask, &mut reps, &mut over, Ghost(pts), Ghost(t), Ghost(ok));
            proof {
                lemma_rep_upto(ts, t, t + 1);
                t = t + 1;
            }
            count += 1;
            rep = rep || pc.quant != 0;
            i = pc.next;
        } else {
            i = j;
        }
        // A sequence with a repeat has fewer than `POSSESS_MAX` pieces
        // (`rep_bound`).
        if rep && count >= POSSESS_MAX {
            return None;
        }
    }
    proof {
        assert(pat_rtoks(pattern@, n as int, c) =~= Seq::<Tok>::empty());
        assert(t == ts.len());
        assert(rseq_from(pattern@, n as int));
        assert(ok);
        lemma_lead_end(ts, leading, lead);
        lemma_clean_end(pattern@, caseless);
    }
    let bitmap = bits_end(Ghost(scanning), pending, &bits, Ghost(ts), Ghost(options));
    let possess = if over {
        None
    } else {
        Some((mask, reps))
    };
    Some((insts, literals, classes, lead, bitmap, possess))
}

/// The direct emit's program of the code `insts`, `literals` and
/// `classes` of the pieces `pts`, every one emitted: `Match` ends it, and
/// the settings are the options'.
fn seal<U: CodeUnit>(
    insts: Vec<Inst>,
    literals: Vec<Vec<U>>,
    classes: Vec<Class>,
    options: &CompileOptions,
    tables: Tables,
    newline: Newline,
    Ghost(pts): Ghost<Seq<Tok>>,
) -> (r: Option<Program<U>>)
    requires
        emitted(insts@, literals@, classes@, pts, pts.len() as int),
        newline as u32 == options.newline,
    ensures
        r matches Some(p) ==> direct_program(&p, pts, options, tables),
{
    let mut insts = insts;
    if try_push(&mut insts, Inst::Match).is_err() {
        return None;
    }
    let ghost t = pts.len() as int;
    proof {
        assert(seq_code(pts, t, literals@.len() as int, classes@.len() as int) =~= Seq::<Inst>::empty());
        assert(seq_lits(pts, t) =~= Seq::<Seq<u32>>::empty());
        assert(seq_classes(pts, t) =~= Seq::<ISet<u32>>::empty());
        assert(insts@ =~= seq_prog(pts));
        assert(values_of(literals@) =~= seq_lits(pts, 0));
        assert(class_sets(classes@) =~= seq_classes(pts, 0));
    }
    let mut prog = Program::new(insts, 0);
    prog.literals = literals;
    prog.classes = classes;
    prog.utf = options.options & UTF != 0;
    prog.ucp = options.options & UCP != 0;
    prog.newline = newline;
    prog.bsr = if options.bsr == 2 {
        Bsr::AnyCrLf
    } else {
        Bsr::Unicode
    };
    prog.compile_options = options.options;
    prog.extra_options = options.extra_options & !CG_PCRE2_EXTRA_NO_LINEAR;
    prog.tables = tables;
    Some(prog)
}

/// Item `i` of `ts` continues a lead: a character, caseless or not.
pub(crate) open spec fn lead_at(ts: Seq<Tok>, i: int) -> bool {
    0 <= i < ts.len() && (ts[i] is Char || ts[i] is CharI)
}

/// How many items of `ts` from `i` on continue a lead ([`lead_at`]), up to
/// the first that does not.
pub(crate) open spec fn lead_len(ts: Seq<Tok>, i: int) -> int
    decreases ts.len() - i,
{
    if lead_at(ts, i) {
        1 + lead_len(ts, i + 1)
    } else {
        0
    }
}

/// The two units a lead position of the token `t` allows: a character
/// twice, a caseless one and its other case.
pub(crate) open spec fn tok_pair(t: Tok) -> (u32, u32) {
    match t {
        Tok::Char(c) => (c, c),
        Tok::CharI(c, o) => (c, o),
        _ => (0, 0),
    }
}

/// The positions of the first `k` items of `ts` ([`tok_pair`]).
pub(crate) open spec fn lead_pairs(ts: Seq<Tok>, k: int) -> Seq<(u32, u32)> {
    Seq::new(k as nat, |j: int| tok_pair(ts[j]))
}

/// The positions the lead of a sequence of items `ts` reads: its
/// characters, caseless or not, before its first other item.
pub(crate) open spec fn lead_chars(ts: Seq<Tok>) -> Seq<(u32, u32)> {
    lead_pairs(ts, lead_len(ts, 0))
}

/// The lead's run from `i` on is `lead_len` long: each item before its
/// end continues it, and the end is the last item or does not.
pub(crate) proof fn lemma_lead_len(ts: Seq<Tok>, i: int)
    requires
        0 <= i <= ts.len(),
    ensures
        0 <= lead_len(ts, i) <= ts.len() - i,
        forall|k: int| i <= k < i + lead_len(ts, i) ==> lead_at(ts, k),
        i + lead_len(ts, i) == ts.len() || !lead_at(ts, i + lead_len(ts, i)),
    decreases ts.len() - i,
{
    if lead_at(ts, i) {
        lemma_lead_len(ts, i + 1);
    }
}

/// A run of lead items from `s` to `e`, with none at `e`, is `e - s` long.
pub(crate) proof fn lemma_lead_len_exact(ts: Seq<Tok>, s: int, e: int)
    requires
        0 <= s <= e <= ts.len(),
        forall|k: int| s <= k < e ==> lead_at(ts, k),
        e == ts.len() || !lead_at(ts, e),
    ensures
        lead_len(ts, s) == e - s,
    decreases e - s,
{
    if s < e {
        lemma_lead_len_exact(ts, s + 1, e);
    }
}

/// A prefix of `k` lead items is in the lead's positions.
pub(crate) proof fn lemma_lead_prefix(ts: Seq<Tok>, k: int)
    requires
        0 <= k <= ts.len(),
        forall|j: int| 0 <= j < k ==> lead_at(ts, j),
    ensures
        k <= lead_len(ts, 0),
        lead_chars(ts).subrange(0, k) == lead_pairs(ts, k),
        !lead_at(ts, k) ==> lead_len(ts, 0) == k,
{
    lemma_lead_len(ts, 0);
    if lead_len(ts, 0) < k {
        assert(lead_at(ts, lead_len(ts, 0)));
    }
    if !lead_at(ts, k) {
        lemma_lead_len_exact(ts, 0, k);
    }
    assert(lead_chars(ts).subrange(0, k) =~= lead_pairs(ts, k));
}

/// The leading literal run of the positions `cs`, as `engine::lead_of`
/// builds it: their first [`LEAD_MAX`], each the two units it allows.
pub(crate) open spec fn run_lead(cs: Seq<(u32, u32)>, l: Lead) -> bool {
    let m = if cs.len() < LEAD_MAX { cs.len() as int } else { LEAD_MAX as int };
    &&& l.len == m
    &&& forall|i: int| 0 <= i < LEAD_MAX ==> #[trigger] l.units@[i] == (if i < m {
        (cs[i].0 as u8, cs[i].1 as u8)
    } else {
        (0u8, 0u8)
    })
    &&& forall|i: int| 0 <= i < crate::driver::LEAD_CHUNKS ==> #[trigger] l.want@[i] == 0
    &&& forall|i: int| 0 <= i < crate::driver::LEAD_CHUNKS ==> #[trigger] l.mask@[i] == 0
    &&& forall|i: int| 0 <= i < crate::driver::LEAD_CHUNKS ==> !(#[trigger] l.wide@[i])
    &&& !l.behind
    &&& l.rare == 0
}

/// The lead of a sequence of pieces (`engine::lead_of` of its IR, whose
/// pieces are [`pat_otoks`] of the pattern under the caller's compile
/// options `o`): the plain characters before its first other piece, a
/// repeated one among them, each with its other case if it is written
/// caselessly (`caseless`, or after a `(?i)`). The tests' second reading
/// of the lead [`compile`] takes as it reads the pieces.
// Every unit before the first other piece is a plain character below
// 0x80, so `as u8` keeps its value.
#[allow(clippy::cast_possible_truncation)]
#[cfg(test)]
pub(crate) fn lead<U: CodeUnit>(pattern: &[U], caseless: bool, Ghost(o): Ghost<u32>) -> (r: Lead)
    requires
        rseq_pattern(pattern@),
        caseless == (o & opt::CASELESS != 0),
    ensures
        run_lead(lead_chars(pat_otoks(pattern@, o)), r),
{
    let pre = has_pre(pattern);
    let from: usize = if pre { 4 } else { 0 };
    let caseless = caseless || pre;
    let ghost c = pre_opts(pattern@, o);
    proof {
        assert((o | 8) & 8 != 0) by (bit_vector);
    }
    let ghost ts = pat_rtoks(pattern@, from as int, c);
    let mut lead = Lead::empty();
    proof {
        lemma_lead_empty(lead_pairs(ts, 0), lead);
        assert(lead_pairs(ts, 0).subrange(0, 0) =~= lead_pairs(ts, 0));
        assert(ts.subrange(0, ts.len() as int) =~= ts);
        lemma_pat_rtoks_len(pattern@, from as int, c);
    }
    let n = pattern.len();
    let mut k: usize = from;
    while k < n
        invariant
            n == pattern@.len(),
            from <= k <= n,
            from as int == pre_len(pattern@),
            c == pre_opts(pattern@, o),
            ts == pat_rtoks(pattern@, from as int, c),
            k - from <= ts.len(),
            caseless == (c & opt::CASELESS != 0),
            rseq_from(pattern@, k as int),
            pat_rtoks(pattern@, k as int, c) == ts.subrange(k - from, ts.len() as int),
            forall|j: int| 0 <= j < k - from ==> lead_at(ts, j),
            forall|j: int| 0 <= j < k - from ==> #[trigger] ts[j] == char_tok(pattern@[j + from].spec_value(), c)
                && pattern@[j + from].spec_value() <= 0x7f,
            run_lead(lead_pairs(ts, k - from), lead),
        decreases n - k,
    {
        let ghost t = k - from;
        proof {
            lemma_rtoks_next(pattern@, k as int, c, ts, t);
            lemma_lead_prefix(ts, t);
            lemma_cls_run(pattern@, cls_from(pattern@, k as int));
        }
        if !is_plain(pattern[k].value()) || (k + 1 < n && is_quant(pattern[k + 1].value())) {
            proof {
                assert(item_at(pattern@, k as int));
                assert(!lead_at(ts, t)) by {
                    if !cls_at(pattern@, k as int) && !quant_at(pattern@, k as int) {
                        assert(pattern@[k as int].spec_value() == 0x2e);
                    }
                }
                lemma_lead_prefix(ts, t);
                assert(lead_pairs(ts, t) =~= lead_chars(ts));
            }
            return lead;
        }
        proof {
            lemma_plain_tok(pattern@, k as int, c);
            assert(!quant_at(pattern@, k as int));
            assert(piece_len(pattern@, k as int) == 1);
            assert forall|j: int| 0 <= j < t + 1 implies lead_at(ts, j) by {}
            lemma_lead_prefix(ts, t + 1);
        }
        let v = pattern[k].value();
        let ch = v as u8;
        // A character written caselessly allows its flip too, itself for
        // a character with no other case.
        let other = if caseless {
            flip(v) as u8
        } else {
            ch
        };
        let ghost l0 = lead;
        let ghost cs = lead_chars(ts);
        proof {
            assert(cs[t] == tok_pair(ts[t]));
        }
        if !lead.push(ch, other) {
            proof {
                assert(cs.subrange(0, t) == lead_pairs(ts, t));
                lemma_lead_full(cs, t, lead);
            }
            return lead;
        }
        proof {
            assert(lead_pairs(ts, t) == cs.subrange(0, t));
            lemma_lead_push(cs, t, l0, lead);
            assert(cs.subrange(0, t + 1) == lead_pairs(ts, t + 1));
        }
        k += 1;
    }
    proof {
        assert(pat_rtoks(pattern@, k as int, c) =~= Seq::<Tok>::empty());
        lemma_lead_prefix(ts, k - from);
        assert(lead_pairs(ts, k - from) =~= lead_chars(ts));
    }
    lead
}

/// [`lead`] of a sequence under the compile options `c`, for the tests,
/// which have no ghost value of their own to pass it.
#[cfg(test)]
pub(crate) fn lead_under<U: CodeUnit>(pattern: &[U], c: u32) -> (r: Lead)
    requires
        rseq_pattern(pattern@),
    ensures
        run_lead(lead_chars(pat_otoks(pattern@, c)), r),
{
    lead(pattern, c & opt::CASELESS != 0, Ghost(c))
}

/// The empty lead is the lead of no positions.
pub(crate) proof fn lemma_lead_empty(cs: Seq<(u32, u32)>, l: Lead)
    requires
        l.len == 0,
        forall|i: int| 0 <= i < LEAD_MAX ==> #[trigger] l.units@[i] == (0u8, 0u8),
        forall|i: int| 0 <= i < crate::driver::LEAD_CHUNKS ==> #[trigger] l.want@[i] == 0,
        forall|i: int| 0 <= i < crate::driver::LEAD_CHUNKS ==> #[trigger] l.mask@[i] == 0,
        forall|i: int| 0 <= i < crate::driver::LEAD_CHUNKS ==> !(#[trigger] l.wide@[i]),
        !l.behind,
        l.rare == 0,
    ensures
        run_lead(cs.subrange(0, 0), l),
{
    let e = cs.subrange(0, 0);
    assert(e.len() == 0);
    assert forall|i: int| 0 <= i < LEAD_MAX implies #[trigger] l.units@[i] == (if i < 0 {
        (e[i].0 as u8, e[i].1 as u8)
    } else {
        (0u8, 0u8)
    }) by {}
}

/// One more position of a run, pushed, extends its lead.
pub(crate) proof fn lemma_lead_push(cs: Seq<(u32, u32)>, k: int, l0: Lead, l1: Lead)
    requires
        0 <= k < cs.len(),
        run_lead(cs.subrange(0, k), l0),
        l0.len < LEAD_MAX,
        Lead::pushed(l0, l1, cs[k].0 as u8, cs[k].1 as u8),
    ensures
        run_lead(cs.subrange(0, k + 1), l1),
{
    assert forall|i: int| 0 <= i < LEAD_MAX implies #[trigger] l1.units@[i] == (if i < k + 1 {
        (cs.subrange(0, k + 1)[i].0 as u8, cs.subrange(0, k + 1)[i].1 as u8)
    } else {
        (0u8, 0u8)
    }) by {
        if i < k {
            assert(cs.subrange(0, k + 1)[i] == cs.subrange(0, k)[i]);
        }
    }
}

/// A full lead takes no more positions: the lead of a prefix of
/// `LEAD_MAX` positions or more is the lead of the whole run.
pub(crate) proof fn lemma_lead_full(cs: Seq<(u32, u32)>, k: int, l: Lead)
    requires
        0 <= k <= cs.len(),
        run_lead(cs.subrange(0, k), l),
        l.len >= LEAD_MAX,
    ensures
        run_lead(cs, l),
{
    assert forall|i: int| 0 <= i < LEAD_MAX implies #[trigger] l.units@[i] == (if i < LEAD_MAX {
        (cs[i].0 as u8, cs[i].1 as u8)
    } else {
        (0u8, 0u8)
    }) by {
        assert(cs.subrange(0, k)[i] == cs[i]);
    }
}

/// No instruction of the first `n` opens or closes a begin: none is open
/// after them.
proof fn lemma_none_open(insts: Seq<Inst>, n: nat)
    requires
        n <= insts.len(),
        forall|pc: int| 0 <= pc < n ==> {
            let i = #[trigger] insts[pc];
            !(i is AtomicStart || i is AtomicEnd || i is LookStart || i is LookEnd)
        },
    ensures
        open_after(insts, n) == Some(Seq::<Open>::empty()),
    decreases n,
{
    if n > 0 {
        lemma_none_open(insts, (n - 1) as nat);
        assert(step_open(Seq::<Open>::empty(), insts[n - 1], n - 1) == Some(Seq::<Open>::empty()));
    }
}

/// The direct emit's program of a sequence is well formed ([`wf`]) and its
/// position registers fit ([`pos_regs_fit`]): what `vm::verify` needs.
pub(crate) proof fn lemma_seq_wf<U: CodeUnit>(p: &Program<U>, ks: Seq<Tok>, options: &CompileOptions, tables: Tables)
    requires
        direct_program(p, ks, options, tables),
        all_pieces(ks),
        ks.len() < SEQ_MAX,
    ensures
        wf(p),
        pos_regs_fit(p),
{
    let insts = p.insts@;
    let code = seq_code(ks, 0, 0, 0);
    lemma_pseq_code(ks, 0, 0, 0);
    assert(insts.len() == code.len() + 1);
    assert(p.literals@.len() == seq_lits(ks, 0).len()) by {
        assert(lit_values(p).len() == p.literals@.len());
    }
    assert(p.classes@.len() == seq_classes(ks, 0).len()) by {
        assert(class_values(p).len() == p.classes@.len());
    }
    assert forall|pc: int| 0 <= pc < insts.len() implies {
        let i = #[trigger] insts[pc];
        &&& !(i is AtomicStart || i is AtomicEnd || i is LookStart || i is LookEnd)
        &&& !(i is Capture || i is RegSet || i is RegIncr)
        &&& inst_ok(p, pc)
        &&& (crate::vm::verify::can_fall_through(i) ==> pc + 1 < insts.len())
    } by {
        if pc < code.len() {
            assert(insts[pc] == code[pc]);
            assert(piece_inst(code[pc], 0, seq_lits(ks, 0).len() as int, 0, seq_classes(ks, 0).len() as int));
            if let Inst::Literal(j) = code[pc] {
                assert(lit_values(p)[j as int] == seq_lits(ks, 0)[j as int]);
                assert(unit_values(p.literals@[j as int]@).len() == p.literals@[j as int]@.len());
            }
            if code[pc] is RepeatOne {
                assert(insts[pc + 1] == code[pc + 1]);
            }
        } else {
            assert(insts[pc] == Inst::Match);
        }
    }
    lemma_none_open(insts, insts.len());
    lemma_balanced_intro(insts);
}

/// The pieces of a sequence of pieces are pieces ([`tok_piece`]).
pub(crate) proof fn lemma_pat_pieces<U: CodeUnit>(p: Seq<U>, i: int, c: u32)
    requires
        0 <= i,
        rseq_from(p, i),
    ensures
        all_pieces(pat_rtoks(p, i, c)),
    decreases p.len() - i,
{
    if i < p.len() {
        lemma_cls_run(p, cls_from(p, i));
        let n = i + piece_len(p, i);
        lemma_pat_pieces(p, n, c);
        let ts = pat_rtoks(p, i, c);
        assert(ts == seq![pat_rtok(p, i, c)] + pat_rtoks(p, n, c));
        assert forall|k: int| 0 <= k < ts.len() implies tok_piece(#[trigger] ts[k]) by {
            if k == 0 {
                if !cls_at(p, i) {
                    assert(seq_unit(p[i].spec_value()));
                }
                assert(tok_item(pat_tok(p, i, c)));
            } else {
                assert(ts[k] == pat_rtoks(p, n, c)[k - 1]);
            }
        }
    }
}

/// Auto-possessification keeps pieces pieces.
pub(crate) proof fn lemma_possessed_pieces(ts: Seq<Tok>, on: bool)
    requires
        all_pieces(ts),
    ensures
        all_pieces(possessed(ts, on)),
{
    assert forall|k: int| 0 <= k < possessed(ts, on).len() implies tok_piece(#[trigger] possessed(ts, on)[k]) by {
        assert(tok_piece(ts[k]));
    }
}

/// The lead's positions are the same once repeats are made possessive.
pub(crate) proof fn lemma_lead_possessed(ts: Seq<Tok>, on: bool)
    ensures
        lead_chars(possessed(ts, on)) == lead_chars(ts),
{
    let ps = possessed(ts, on);
    lemma_possessed_frame(ts, on);
    lemma_lead_len(ts, 0);
    let e = lead_len(ts, 0);
    assert forall|k: int| 0 <= k < e implies lead_at(ps, k) by {
        assert(lead_at(ts, k));
    }
    assert(e == ts.len() || !lead_at(ps, e)) by {
        if e < ts.len() {
            assert(!lead_at(ts, e));
            if ps[e] is Char || ps[e] is CharI {
                assert(!(ts[e] is Rep));
            }
        }
    }
    lemma_lead_len_exact(ps, 0, e);
    assert(lead_chars(ps) =~= lead_chars(ts)) by {
        assert forall|k: int| 0 <= k < e implies tok_pair(ps[k]) == tok_pair(ts[k]) by {
            assert(lead_at(ts, k));
        }
    }
}

} // verus!
