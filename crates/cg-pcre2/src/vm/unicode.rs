//! Unicode-dependent instructions and UTF decoding for the VM (design 4.6).
//!
//! The core interpreter calls [`decode`] and [`decode_before`] for UTF
//! characters longer than one code unit (single-unit characters never get
//! here), [`class_prop`] for class property items, and [`step`] for the
//! `Prop`, `CaselessSet`, `ExtGrapheme`, `AnyNewline`, `HSpace` and
//! `VSpace` instructions. `UcpWordBoundary` runs with `\b` in the core
//! interpreter, with [`is_ucp_word`] as its word test.
//! [`caseless_backref`] is the caseless backreference comparison for
//! `assert.rs`.
//!
//! Decoding goes through the total decoder of the code unit's width
//! (`CodeUnit::decode`, design 4.9: `cg_pcre2_syntax::utf`, `utf16` or
//! `utf32`). An invalid sequence decodes to "no character", so no
//! instruction matches it, negated ones (`\P`, `\H`, `[^...]`) included.
//! That is what `PCRE2_MATCH_INVALID_UTF` requires, and it keeps
//! `PCRE2_NO_UTF_CHECK` on a bad subject well defined (design 6). The
//! exception is what upstream reads as a character in an unchecked subject
//! (`CodeUnit::unchecked_char_at`): an encoded surrogate in UTF-8, a lone
//! surrogate in UTF-16, a surrogate or a value above U+10FFFF in UTF-32. Every property lookup goes
//! through `cg_pcre2_unicode`, whose tables give values above U+10FFFF a
//! default record.

// Verus does not support let chains, so the verified code here writes them
// as nested `if`s.
#![allow(clippy::collapsible_if, clippy::while_let_loop)]

use cg_pcre2_syntax::utf::Decoded;
use cg_pcre2_syntax::{Width, codes};
use cg_pcre2_unicode::props::{
    self as uprops, BidiClass, BoolProp, CategoryGroup, GeneralCategory, GraphemeBreak, Script,
};
use cg_pcre2_unicode::{Property as UProp, case, has_property};

#[cfg(verus_keep_ghost)]
use super::cluster::{
    Walk, back_at, cluster_end, cluster_run, epx, gb_bit, gb_esz, gb_hangul_l, gb_of, gb_prepend,
    gb_row_at, joins_spec, lemma_back_start, lemma_back_turn, lemma_epx_unfold, lemma_ri_unfold,
    prev_bnd, ri_before, ri_run_ok, walk_last, walk_next, walk_start, xback, xback_loop,
};
#[cfg(verus_keep_ghost)]
use super::exec::lemma_inspected_chain;
use super::exec::{CodeUnit, Machine, Step, back_char, suffix, units_at};
use super::prog::{Bsr, ClassProp, Inst, Program, PropKind, Property};
#[cfg(verus_keep_ghost)]
use super::spec::{
    caseless_eq_spec, char_at_spec, char_before_spec, decode_before_spec, decode_spec,
    literal_i_spec, lower_unit_spec, opt_int, opt_len, ref_fold_ok, refu_walk, split_char_spec,
};
use super::stack::RiRun;
#[cfg(verus_keep_ghost)]
use super::witness::{first_item, newline_first, unit, unit_ok};
use crate::options;
use crate::tables::Tables;
use vstd::prelude::*;

verus! {

pub(crate) const INTERNAL: i32 = codes::ERROR_INTERNAL;

/// Runs a Unicode instruction.
pub(crate) fn step<U: CodeUnit>(m: &mut Machine<'_, '_, U>, inst: Inst) -> (r: Result<Step, i32>)
    requires
        old(m).window(),
    ensures
        r is Ok ==> final(m).same_run(old(m)),
        r is Ok ==> final(m).input == old(m).input,
        r matches Ok(Step::Next) ==> old(m).pos < final(m).pos <= old(m).input.subject@.len(),
        r matches Ok(s) ==> s is Next || s is Fail,
        r is Ok ==> inst is Prop || inst is CaselessSet || inst is ExtGrapheme || inst is AnyNewline || inst is HSpace
            || inst is VSpace,
        r matches Ok(Step::Next) && first_item(inst) && !old(m).prog.utf ==> unit_ok(
            old(m).prog,
            inst,
            unit(old(m).whole@, old(m).pos as int),
        ),
        // VS-X-b: a lone `\X` as the state model's run induction takes it.
        inst is ExtGrapheme ==> xg_stepped(old(m), final(m), r),
        // VS-R: a lone `\R` as the state model's run induction takes it.
        inst is AnyNewline ==> nl_stepped(old(m), final(m), r),
        // VS-prop: a `\p{..}` or `\P{..}` as the state model's local item.
        inst matches Inst::Prop { prop, negated } ==> super::spec_prop::prop_stepped(old(m), final(m), r, prop, negated),
        // VS-cset: a caseless set as the state model's local item.
        inst matches Inst::CaselessSet(i) ==> super::spec_cset::cset_stepped(old(m), final(m), r, i),
{
    match inst {
        Inst::Prop { prop, negated } => {
            proof {
                reveal(super::spec_prop::prop_local);
                reveal(super::spec_prop::prop_ok);
                reveal(super::spec_prop::prop_char);
            }
            let prop = to_unicode(prop)?;
            char_if(m, |c: u32| -> (t: bool) ensures t == (has_prop(c, prop) != negated) { has_property(c, prop) != negated })
        },
        Inst::CaselessSet(i) => {
            let prog = m.prog;
            let k = match usize::try_from(i) {
                Ok(k) => k,
                Err(_) => return Err(INTERNAL),
            };
            if k >= prog.sets.len() {
                return Err(INTERNAL);
            }
            proof {
                reveal(super::spec_cset::cset_char);
            }
            char_in_set(m, prog.sets[k].as_slice())
        },
        Inst::ExtGrapheme => ext_grapheme(m),
        Inst::AnyNewline => any_newline(m, true),
        Inst::HSpace { negated } => char_if(m, |c: u32| is_hspace(c) != negated),
        Inst::VSpace { negated } => char_if(m, |c: u32| is_vspace(c) != negated),
        _ => Err(INTERNAL),
    }
}

/// UB1: where the units UCP's `\b` (`negated`: `\B`) reads at `pos` are
/// ASCII characters, it answers as ASCII's. `Machine::step` runs it
/// (`step_anchor`) as `ucp_boundary_spec` states (`boundary_stepped`).
pub(crate) proof fn lemma_ucp_ascii<U: CodeUnit>(s: Seq<U>, floor: int, utf: bool, pos: int, negated: bool)
    requires
        0 <= floor,
        0 <= pos,
        ascii_around(s, floor, pos),
    ensures
        super::spec::ucp_boundary_spec(s, floor, utf, pos, negated) == (ascii_boundary(s, floor, pos) != negated),
{
    reveal(super::spec::char_before_spec);
    reveal(super::spec::boundary_char_before_spec);
    reveal(super::spec::char_at_spec);
    reveal(super::spec::split_unit_spec);
    if floor < pos {
        cg_pcre2_unicode::props::lemma_xwd_ascii(s[pos - 1].spec_value());
    }
    if pos < s.len() {
        cg_pcre2_unicode::props::lemma_xwd_ascii(s[pos].spec_value());
    }
}

/// Decodes the UTF character at `pos`: its value and length in units.
/// Total: an invalid sequence (or `pos` at or past the end) gives `None`,
/// which no instruction matches, except where upstream reads a character
/// in an unchecked subject (`CodeUnit::unchecked_char_at`; the module
/// comment).
#[inline]
pub(crate) fn decode<U: CodeUnit>(subject: &[U], pos: usize) -> (r: Result<Option<(u32, usize)>, i32>)
    ensures
        r is Ok,
        r matches Ok(x) ==> opt_len(x) == decode_spec(subject@, pos as int),
        r matches Ok(Some((_, len))) ==> 1 <= len && pos + len <= subject@.len(),
{
    Ok(match U::decode(subject, pos) {
        Some((Decoded::Char(ch), len)) => Some((u32::from(ch), len)),
        Some((Decoded::Invalid, _)) => U::unchecked_char_at(subject, pos),
        None => None,
    })
}

/// Decodes the UTF character that ends at `pos` (`pos > 0`). `None` when
/// that character is invalid (or `pos` is 0 or past the end), except where
/// upstream reads a character in an unchecked subject, as [`decode`].
///
/// The character is the one [`CodeUnit::prev_char_start`] finds, if it
/// decodes to a character that ends exactly at `pos`. Otherwise the units
/// before `pos` may be what upstream reads unchecked: an encoded surrogate
/// (three units, which the decoder takes for invalid units one at a time)
/// in UTF-8, one unit in UTF-16 and UTF-32.
pub(crate) fn decode_before<U: CodeUnit>(
    subject: &[U],
    pos: usize,
) -> (r: Option<(u32, usize)>)
    ensures
        r matches Some((_, len)) ==> 1 <= len <= pos,
        opt_len(r) == decode_before_spec(subject@, pos as int),
{
    let start = U::prev_char_start(subject, pos)?;
    if let Some((Decoded::Char(ch), len)) = U::decode(subject, start) {
        if start.checked_add(len) == Some(pos) {
            return Some((u32::from(ch), len));
        }
    }
    let back = match U::WIDTH {
        Width::W8 => 3,
        Width::W16 | Width::W32 => 1,
    };
    // (`checked_sub(back).and_then(unchecked_char_at).filter(len == back)`.)
    match pos.checked_sub(back) {
        Some(s) => match U::unchecked_char_at(subject, s) {
            Some((c, len)) if len == back => Some((c, len)),
            _ => None,
        },
        None => None,
    }
}

/// The character `pos` is inside, which only `\C` leaves a match at: its
/// value, `pos` minus its start, and its length. `None` when `pos` is not
/// strictly inside one. The character is what [`decode`] reads, so in an
/// unchecked subject it may be an encoded surrogate in UTF-8.
///
/// Upstream's `\b` reads this character before `pos` (`BACKCHAR` from
/// `pos - 1`, then `GETCHAR`, pcre2_match.c `OP_WORD_BOUNDARY`), and the
/// unit at `pos` after it, as a character of its own (`GETCHAR` at a
/// UTF-8 continuation byte or a UTF-16 low surrogate). A UTF-32 character
/// is one unit, so nothing is inside one.
pub(crate) fn split_char<U: CodeUnit>(subject: &[U], pos: usize) -> (r: Option<(u32, usize, usize)>)
    ensures
        r matches Some((c, k, n)) ==> split_char_spec(subject@, pos as int, 1) == Some((c, k as int, n as int)),
        r is None ==> split_char_spec(subject@, pos as int, 1) is None,
        r matches Some((_, k, n)) ==> 1 <= k <= pos && k < n && pos - k + n <= subject@.len(),
{
    if pos >= subject.len() {
        return None;
    }
    let mut k: usize = 1;
    while k <= 3
        invariant
            1 <= k <= 4,
            pos < subject@.len(),
            split_char_spec(subject@, pos as int, 1) == split_char_spec(subject@, pos as int, k as int),
        decreases 4 - k,
    {
        if k > pos {
            return None;
        }
        if let Ok(Some((c, len))) = decode(subject, pos - k) {
            if len > k {
                return Some((c, k, len));
            }
        }
        k += 1;
    }
    None
}

/// What `has_property` answers for `c` and `prop`: cg-pcre2-unicode's
/// specification of it, a function of its arguments and the generated
/// tables.
pub(crate) open spec fn has_prop(c: u32, prop: UProp) -> bool {
    cg_pcre2_unicode::props::spec_has_property(c, prop)
}

/// cg-pcre2-unicode's `has_property`, named in specifications as
/// [`has_prop`].
fn has_property_of(c: u32, prop: UProp) -> (r: bool)
    ensures
        r == has_prop(c, prop),
{
    has_property(c, prop)
}

/// The Unicode property `p` stands for, of the kind `p.kind` names.
/// (Which value of the kind is the generated tables' `from_u8`, which
/// states no contract.)
pub(crate) open spec fn kind_of(p: Property, u: UProp) -> bool {
    match p.kind {
        PropKind::Any => u == UProp::Any,
        PropKind::LetterCased => u == UProp::LAmp,
        PropKind::GeneralCategory => u is Group,
        PropKind::Category => u is Category,
        PropKind::Script => u is Script,
        PropKind::ScriptExtensions => u is ScriptExtensions,
        PropKind::BidiClass => u is Bidi,
        PropKind::Binary => u is Bool,
        PropKind::Xan => u == UProp::Xan,
        PropKind::Xps => u == UProp::Xps,
        PropKind::Xsp => u == UProp::Xsp,
        PropKind::Xwd => u == UProp::Xwd,
        PropKind::Xuc => u == UProp::Xuc,
    }
}

/// What `to_unicode` answers for `p`, when it answers: the generated
/// tables' `from_u8` of `p.value` in the enum `p.kind` names. (A value
/// past 255 is no `ucp_*` number, and `to_unicode` rejects it.)
pub(crate) open spec fn operand(p: Property) -> UProp {
    let v = p.value as u8;
    match p.kind {
        PropKind::Any => UProp::Any,
        PropKind::LetterCased => UProp::LAmp,
        PropKind::GeneralCategory => match CategoryGroup::spec_from_u8(v) {
            Some(g) => UProp::Group(g),
            None => UProp::Any,
        },
        PropKind::Category => match GeneralCategory::spec_from_u8(v) {
            Some(c) => UProp::Category(c),
            None => UProp::Any,
        },
        PropKind::Script => match Script::spec_from_u8(v) {
            Some(s) => UProp::Script(s),
            None => UProp::Any,
        },
        PropKind::ScriptExtensions => match Script::spec_from_u8(v) {
            Some(s) => UProp::ScriptExtensions(s),
            None => UProp::Any,
        },
        PropKind::BidiClass => match BidiClass::spec_from_u8(v) {
            Some(b) => UProp::Bidi(b),
            None => UProp::Any,
        },
        PropKind::Binary => match BoolProp::spec_from_u8(v) {
            Some(b) => UProp::Bool(b),
            None => UProp::Any,
        },
        PropKind::Xan => UProp::Xan,
        PropKind::Xps => UProp::Xps,
        PropKind::Xsp => UProp::Xsp,
        PropKind::Xwd => UProp::Xwd,
        PropKind::Xuc => UProp::Xuc,
    }
}

/// Whether `to_unicode` converts `p`: a kind with a value takes one
/// below 256 that the generated tables' `from_u8` knows.
pub(crate) open spec fn operand_ok(p: Property) -> bool {
    let v = p.value as u8;
    match p.kind {
        PropKind::GeneralCategory => p.value < 256 && CategoryGroup::spec_from_u8(v) is Some,
        PropKind::Category => p.value < 256 && GeneralCategory::spec_from_u8(v) is Some,
        PropKind::Script => p.value < 256 && Script::spec_from_u8(v) is Some,
        PropKind::ScriptExtensions => p.value < 256 && Script::spec_from_u8(v) is Some,
        PropKind::BidiClass => p.value < 256 && BidiClass::spec_from_u8(v) is Some,
        PropKind::Binary => p.value < 256 && BoolProp::spec_from_u8(v) is Some,
        _ => true,
    }
}

/// [`operand_ok`], decided: whether [`prop_holds`] answers for an item
/// with the property `p`.
pub(crate) fn operand_known(p: Property) -> (r: bool)
    ensures
        r == operand_ok(p),
{
    let v = match u8::try_from(p.value) {
        Ok(v) => v,
        Err(_) => {
            return !matches!(
            p.kind,
            PropKind::GeneralCategory | PropKind::Category | PropKind::Script | PropKind::ScriptExtensions
                | PropKind::BidiClass | PropKind::Binary
            );
        },
    };
    match p.kind {
        PropKind::GeneralCategory => CategoryGroup::from_u8(v).is_some(),
        PropKind::Category => GeneralCategory::from_u8(v).is_some(),
        PropKind::Script | PropKind::ScriptExtensions => Script::from_u8(v).is_some(),
        PropKind::BidiClass => BidiClass::from_u8(v).is_some(),
        PropKind::Binary => BoolProp::from_u8(v).is_some(),
        _ => true,
    }
}

/// [`to_unicode`], named in specifications as [`operand`].
pub(crate) fn operand_of(p: Property) -> (r: Result<UProp, i32>)
    ensures
        r matches Err(e) ==> e == INTERNAL,
        r is Err ==> !operand_ok(p),
        r matches Ok(u) ==> u == operand(p) && kind_of(p, u),
{
    to_unicode(p)
}

/// Whether `c` passes the class property item `item`, when it is a valid
/// property: `has_property` on the property it stands for, inverted when
/// negated.
pub(crate) open spec fn prop_spec(item: ClassProp, c: u32) -> bool {
    has_prop(c, operand(item.prop)) != item.negated
}

/// [`class_prop`] without a machine, which it does not use.
pub(crate) fn prop_holds(item: &ClassProp, c: u32) -> (r: Result<bool, i32>)
    ensures
        r matches Err(e) ==> e == codes::ERROR_INTERNAL,
        r matches Ok(b) ==> b == prop_spec(*item, c),
        r is Err ==> !operand_ok(item.prop),
{
    Ok(has_property_of(c, operand_of(item.prop)?) != item.negated)
}

/// The VM's property operand as the Unicode crate's property. The values
/// are PCRE2's `ucp_*` numbers, which the generated enums share; a value
/// out of range is a broken program.
fn to_unicode(p: Property) -> (r: Result<UProp, i32>)
    ensures
        r matches Ok(u) ==> kind_of(p, u) && u == operand(p),
        r matches Err(e) ==> e == INTERNAL,
        r is Err ==> !operand_ok(p),
{
    let v = || -> (r: Result<u8, i32>)
        ensures
            r matches Ok(x) ==> x as u16 == p.value,
            r matches Err(e) ==> e == INTERNAL,
            r is Err ==> p.value >= 256,
        { u8::try_from(p.value).map_err(|_| -> (e: i32) ensures e == INTERNAL { INTERNAL }) };
    Ok(match p.kind {
        PropKind::Any => UProp::Any,
        PropKind::LetterCased => UProp::LAmp,
        PropKind::GeneralCategory => UProp::Group(CategoryGroup::from_u8(v()?).ok_or(INTERNAL)?),
        PropKind::Category => UProp::Category(GeneralCategory::from_u8(v()?).ok_or(INTERNAL)?),
        PropKind::Script => UProp::Script(Script::from_u8(v()?).ok_or(INTERNAL)?),
        PropKind::ScriptExtensions => UProp::ScriptExtensions(Script::from_u8(v()?).ok_or(INTERNAL)?),
        PropKind::BidiClass => UProp::Bidi(BidiClass::from_u8(v()?).ok_or(INTERNAL)?),
        PropKind::Binary => UProp::Bool(BoolProp::from_u8(v()?).ok_or(INTERNAL)?),
        PropKind::Xan => UProp::Xan,
        PropKind::Xps => UProp::Xps,
        PropKind::Xsp => UProp::Xsp,
        PropKind::Xwd => UProp::Xwd,
        PropKind::Xuc => UProp::Xuc,
    })
}

/// The units `\b` reads at `pos` in `s` (the one before, unless `pos` is at
/// `floor`, and the one at `pos`, unless at the end) are whole ASCII
/// characters.
pub(crate) open spec fn ascii_around<U: CodeUnit>(s: Seq<U>, floor: int, pos: int) -> bool {
    &&& pos <= s.len()
    &&& (floor < pos ==> s[pos - 1].spec_single() && s[pos - 1].spec_value() < 0x80)
    &&& (pos < s.len() ==> s[pos].spec_single() && s[pos].spec_value() < 0x80)
}

/// ASCII's `\b` at `pos` in `s` (regex-automata's `Look::WordAscii`), with
/// nothing before `floor`.
pub(crate) open spec fn ascii_boundary<U: CodeUnit>(s: Seq<U>, floor: int, pos: int) -> bool {
    let before = floor < pos && cg_pcre2_unicode::props::spec_ascii_word(s[pos - 1].spec_value());
    let after = pos < s.len() && cg_pcre2_unicode::props::spec_ascii_word(s[pos].spec_value());
    before != after
}

/// `\b` with `PCRE2_UCP`: letters, numbers, Mn and Pc (upstream's
/// `OP_UCP_WORD_BOUNDARY`, the same set as `\p{Xwd}`).
pub(crate) fn is_ucp_word(c: u32) -> (r: bool)
    ensures
        r == has_prop(c, UProp::Xwd),
{
    has_property_of(c, UProp::Xwd)
}

/// Upstream's `HSPACE_CASES`.
pub(crate) fn is_hspace(c: u32) -> (r: bool)
    ensures
        r == (c == 0x09 || c == 0x20 || c == 0xa0 || c == 0x1680 || c == 0x180e || (0x2000 <= c
            && c <= 0x200a) || c == 0x202f || c == 0x205f || c == 0x3000),
{
    matches!(
        c,
        0x09 | 0x20 | 0xa0 | 0x1680 | 0x180e | 0x2000..=0x200a | 0x202f | 0x205f | 0x3000
    )
}

/// Upstream's `VSPACE_CASES`.
pub(crate) fn is_vspace(c: u32) -> (r: bool)
    ensures
        r == ((0x0a <= c && c <= 0x0d) || c == 0x85 || c == 0x2028 || c == 0x2029),
{
    matches!(c, 0x0a..=0x0d | 0x85 | 0x2028 | 0x2029)
}

/// True if character `c` matches a class property item.
pub(crate) fn class_prop<U: CodeUnit>(m: &Machine<'_, '_, U>, item: &ClassProp, c: u32) -> (r: Result<
    bool,
    i32,
>)
    ensures
        r matches Err(e) ==> e == codes::ERROR_INTERNAL,
        r matches Ok(b) ==> b == prop_spec(*item, c),
{
    let _ = m;
    prop_holds(item, c)
}

/// Consumes one character if it passes `test`.
fn char_if<U: CodeUnit, F: Fn(u32) -> bool>(m: &mut Machine<'_, '_, U>, test: F) -> (r: Result<Step, i32>)
    requires
        old(m).window(),
        forall|x: u32| test.requires((x,)),
    ensures
        r is Ok ==> final(m).same_run(old(m)),
        r is Ok ==> final(m).input == old(m).input,
        r matches Ok(Step::Next) ==> old(m).pos < final(m).pos <= old(m).input.subject@.len(),
        r matches Ok(s) ==> s is Next || s is Fail,
        // VS-prop: what `Machine::char_test` states of a local item, over
        // `test`'s answer for the character at the position.
        r is Ok,
        final(m).quiet(old(m), r),
        final(m).kept_cfg(old(m)),
        final(m).read_near(old(m)),
        r matches Ok(Step::Next) ==> final(m).read_within(old(m)),
        r matches Ok(Step::Next) ==> (char_at_spec(old(m).input.subject@, old(m).prog.utf, old(m).pos as int) matches Some(
            (c, n),
        ) && final(m).pos == old(m).pos + n && test.ensures((c,), true)),
        r matches Ok(Step::Fail) ==> (char_at_spec(old(m).input.subject@, old(m).prog.utf, old(m).pos as int) matches Some(
            (c, n),
        ) ==> test.ensures((c,), false)),
{
    proof {
        super::spec::lemma_char_len(m.input.subject@, m.prog.utf, m.pos as int);
    }
    // (A guarded arm, `Some((c, len)) if test(c)`.)
    match m.char_at(m.pos)? {
        Some((c, len)) => {
            if test(c) {
                m.advance(len)
            } else {
                Ok(Step::Fail)
            }
        },
        None => Ok(Step::Fail),
    }
}

/// Consumes one character if it is in `set` (a [`Inst::CaselessSet`]).
fn char_in_set<U: CodeUnit>(m: &mut Machine<'_, '_, U>, set: &[u32]) -> (r: Result<Step, i32>)
    requires
        old(m).window(),
    ensures
        r is Ok ==> final(m).same_run(old(m)),
        r is Ok ==> final(m).input == old(m).input,
        r matches Ok(Step::Next) ==> old(m).pos < final(m).pos <= old(m).input.subject@.len(),
        r matches Ok(s) ==> s is Next || s is Fail,
        r matches Ok(Step::Next) ==> (!old(m).prog.utf ==> set@.contains(unit(old(m).whole@, old(m).pos as int))),
        // VS-cset: what `Machine::char_test` states of a local item, over
        // the set's membership of the character at the position.
        r is Ok,
        final(m).quiet(old(m), r),
        final(m).kept_cfg(old(m)),
        final(m).read_near(old(m)),
        r matches Ok(Step::Next) ==> final(m).read_within(old(m)),
        r matches Ok(Step::Next) ==> (char_at_spec(old(m).input.subject@, old(m).prog.utf, old(m).pos as int) matches Some(
            (c, n),
        ) && final(m).pos == old(m).pos + n && set@.contains(c)),
        r matches Ok(Step::Fail) ==> (char_at_spec(old(m).input.subject@, old(m).prog.utf, old(m).pos as int) matches Some(
            (c, n),
        ) ==> !set@.contains(c)),
{
    proof {
        super::spec::lemma_char_len(m.input.subject@, m.prog.utf, m.pos as int);
    }
    // (A guarded arm, `Some((c, len)) if set.contains(&c)`.)
    match m.char_at(m.pos)? {
        Some((c, len)) => {
            if set_has(set, c) {
                m.advance(len)
            } else {
                Ok(Step::Fail)
            }
        },
        None => Ok(Step::Fail),
    }
}

/// `set.contains(&c)`.
fn set_has(set: &[u32], c: u32) -> (r: bool)
    ensures
        r == set@.contains(c),
{
    let mut i: usize = 0;
    while i < set.len()
        invariant
            forall|j: int| 0 <= j < i ==> set@[j] != c,
        decreases set.len() - i,
    {
        if set[i] == c {
            return true;
        }
        i += 1;
    }
    false
}

/// `\R` (upstream's `OP_ANYNL`): CRLF as one unit, CR, LF, and with
/// `PCRE2_BSR_UNICODE` also VT, FF, NEL, LS and PS. It does not backtrack
/// from CRLF to CR.
///
/// `cr_partial` is false for the item of a `\R` repeat ([`Inst::RepeatOne`]):
/// upstream's repeated `OP_ANYNL` takes a CR at the end without the
/// partial check that a single `\R` makes there (#281).
pub(crate) fn any_newline<U: CodeUnit>(m: &mut Machine<'_, '_, U>, cr_partial: bool) -> (r: Result<Step, i32>)
    requires
        old(m).window(),
    ensures
        final(m).quiet(old(m), r),
        r matches Ok(Step::Next) ==> (!old(m).prog.utf ==> newline_first(old(m).prog, unit(old(m).whole@, old(m).pos as int))),
        r is Ok ==> final(m).same_run(old(m)),
        r is Ok ==> final(m).input == old(m).input,
        r matches Ok(Step::Next) ==> old(m).pos < final(m).pos <= old(m).input.subject@.len(),
        r matches Ok(s) ==> s is Next || s is Fail,
        // VS-R: as the state model's run induction takes it.
        nl_stepped(old(m), final(m), r),
{
    proof {
        // VS-R: the subject's length is a `usize`, so the checked
        // additions within it never fail.
        vstd::slice::axiom_spec_len(m.input.subject);
        reveal(char_at_spec);
    }
    let pos = m.pos;
    // (`let Some((c, len)) = m.char_at(pos)? else`.)
    let (c, len) = match m.char_at(pos)? {
        Some(cl) => cl,
        None => return Ok(Step::Fail),
    };
    match c {
        0x0d => {
            let next = pos.checked_add(len).ok_or(INTERNAL)?;
            if cr_partial && next == m.subject().len() {
                // An LF could follow.
                m.end_reached(next);
            }
            let lf = m.subject().get(next).is_some_and(|u: &U| -> (b: bool)
                ensures
                    b == (u.spec_value() == 0x0a),
                { u.value() == 0x0a });
            m.advance(if lf {
                len.checked_add(1).ok_or(INTERNAL)?
            } else {
                len
            })
        },
        0x0a => m.advance(len),
        // (One arm, `0x0b | 0x0c | 0x85 | 0x2028 | 0x2029 if bsr ==
        // Unicode`, before `_ => Fail`.)
        0x0b | 0x0c | 0x85 | 0x2028 | 0x2029 => {
            if matches!(m.prog.bsr, Bsr::Unicode) {
                m.advance(len)
            } else {
                Ok(Step::Fail)
            }
        },
        _ => Ok(Step::Fail),
    }
}

/// The bit for grapheme break property `g` in a [`GB_TABLE`] row.
const fn gb(g: GraphemeBreak) -> (r: u32)
    ensures
        r == gb_bit(g),
{
    proof {
        assert(g as u32 <= 14);
    }
    1 << g as u32
}

/// Extend, SpacingMark and ZWJ: the right-hand properties that join after
/// most left ones.
exec const GB_ESZ: u32
    ensures
        GB_ESZ == gb_esz(),
{
    gb(GraphemeBreak::Extend) | gb(GraphemeBreak::SpacingMark) | gb(GraphemeBreak::Zwj)
}

/// What a Hangul L joins.
exec const GB_HANGUL_L: u32
    ensures
        GB_HANGUL_L == gb_hangul_l(),
{
    gb(GraphemeBreak::L) | gb(GraphemeBreak::V) | gb(GraphemeBreak::Lv) | gb(GraphemeBreak::Lvt)
}

/// What a Prepend joins.
exec const GB_PREPEND: u32
    ensures
        GB_PREPEND == gb_prepend(),
{
    GB_ESZ | gb(GraphemeBreak::Prepend) | gb(GraphemeBreak::L) | gb(GraphemeBreak::V) | gb(GraphemeBreak::T) | gb(
        GraphemeBreak::Lv,
    ) | gb(GraphemeBreak::Lvt) | gb(GraphemeBreak::Other) | gb(GraphemeBreak::RegionalIndicator)
}

/// Upstream's `ucp_gbtable`: bit `r` of entry `l` is set when there is no
/// grapheme break between a left character of break property `l` and a
/// right one of property `r`. Indexed by `GraphemeBreak` value. Rows in
/// `GraphemeBreak` order: CR, LF, Control, Extend, Prepend, SpacingMark, L,
/// V, T, LV, LVT, Regional_Indicator, Other, ZWJ, Extended_Pictographic.
exec const GB_TABLE: [u32; 15]
    ensures
        forall|i: int| 0 <= i < 15 ==> #[trigger] GB_TABLE@[i] == gb_row_at(i),
{
    [
        gb(GraphemeBreak::Lf),
        0,
        0,
        GB_ESZ,
        GB_PREPEND,
        GB_ESZ,
        GB_ESZ | GB_HANGUL_L,
        GB_ESZ | gb(GraphemeBreak::V) | gb(GraphemeBreak::T),
        GB_ESZ | gb(GraphemeBreak::T),
        GB_ESZ | gb(GraphemeBreak::V) | gb(GraphemeBreak::T),
        GB_ESZ | gb(GraphemeBreak::T),
        gb(GraphemeBreak::RegionalIndicator),
        GB_ESZ,
        GB_ESZ | gb(GraphemeBreak::ExtendedPictographic),
        GB_ESZ,
    ]
}

/// The grapheme break property of `c`.
pub(crate) fn grapheme_break(c: u32) -> (r: GraphemeBreak)
    ensures
        r == gb_of(c),
{
    uprops::props(c).grapheme_break
}

/// No grapheme break between a left character of property `left` and a
/// right one of property `right`: one `GB_TABLE` lookup. The DFA's
/// `extuni` shares it.
pub(crate) fn joins(left: GraphemeBreak, right: GraphemeBreak) -> (b: bool)
    ensures
        b == joins_spec(left, right),
{
    proof {
        assert(left as u8 <= 14);
        assert(right as u32 <= 14);
    }
    GB_TABLE[usize::from(left as u8)] & (1 << right as u32) != 0
}

/// `\X`: an extended grapheme cluster, as upstream's `extuni` computes it
/// (the `ucp_gbtable` pairs plus the Extended_Pictographic ZWJ and
/// Regional_Indicator pairing rules). An invalid sequence ends a cluster
/// and never starts one.
fn ext_grapheme<U: CodeUnit>(m: &mut Machine<'_, '_, U>) -> (r: Result<Step, i32>)
    requires
        old(m).window(),
    ensures
        r is Ok ==> final(m).same_run(old(m)),
        r is Ok ==> final(m).input == old(m).input,
        r matches Ok(Step::Next) ==> old(m).pos < final(m).pos <= old(m).input.subject@.len(),
        r matches Ok(s) ==> s is Next || s is Fail,
        // GB1: it ends where the forward walk's spec ends the cluster, with
        // a sound Regional_Indicator cache ([`ri_sound`]), which it keeps.
        r matches Ok(Step::Fail) ==> cluster_end(old(m).input.subject@, old(m).floor as int, old(m).prog.utf, old(m).pos as int) is None,
        r matches Ok(Step::Next) && ri_sound(old(m)) ==> cluster_end(
            old(m).input.subject@,
            old(m).floor as int,
            old(m).prog.utf,
            old(m).pos as int,
        ) == Some(final(m).pos as int),
        r is Ok && ri_sound(old(m)) ==> ri_sound(final(m)),
        // VS-X-b: as the state model's run induction takes it.
        xg_stepped(old(m), final(m), r),
{
    proof {
        reveal(ri_fits);
    }
    let ghost s = old(m).input.subject@;
    let ghost wf = old(m).floor as int;
    let ghost utf = old(m).prog.utf;
    let ghost sound = ri_sound(old(m));
    proof {
        // VS-X-b: the subject's length is a `usize`, so the checked
        // additions within it never fail.
        vstd::slice::axiom_spec_len(m.input.subject);
    }
    let pos = m.pos;
    // (`let Some((c, len)) = m.char_at(pos)? else`.)
    let (c, len) = match m.char_at(pos)? {
        Some(cl) => cl,
        None => return Ok(Step::Fail),
    };
    let mut lgb = grapheme_break(c);
    let mut left = pos;
    let mut end = pos.checked_add(len).ok_or(INTERNAL)?;
    let mut was_ep_zwj = false;
    let ghost w0 = walk_start(s, utf, pos as int)->0;
    // (A `while let Some((c, len)) = m.char_at(end)?` loop.)
    loop
        invariant
            m.window(),
            pos <= left < end <= m.input.subject@.len(),
            m.pos == pos,
            m.same_run(old(m)),
            m.kept_cfg(old(m)),
            m.input == old(m).input,
            m.input.subject@.len() <= usize::MAX,
            s == old(m).input.subject@ && wf == old(m).floor as int && utf == old(m).prog.utf,
            sound == ri_sound(old(m)),
            w0 == walk_start(s, utf, pos as int)->0,
            sound ==> ri_sound(m),
            sound ==> walk_last(s, wf, utf, Walk { left: left as int, end: end as int, lgb, wez: was_ep_zwj })
                == walk_last(s, wf, utf, w0),
        ensures
            sound ==> walk_next(s, wf, utf, Walk { left: left as int, end: end as int, lgb, wez: was_ep_zwj }) is None,
        decreases m.input.subject@.len() - end,
    {
        let ghost cur = Walk { left: left as int, end: end as int, lgb, wez: was_ep_zwj };
        proof {
            reveal(ri_fits);
        }
        let (c, len) = match m.char_at(end)? {
            Some(cl) => cl,
            None => break,
        };
        let rgb = grapheme_break(c);
        if !joins(lgb, rgb) {
            break;
        }
        // ZWJ joins an Extended_Pictographic only after another one.
        if lgb == GraphemeBreak::Zwj && rgb == GraphemeBreak::ExtendedPictographic && !was_ep_zwj {
            break;
        }
        // Two Regional_Indicators join only after an even number of them.
        if lgb == GraphemeBreak::RegionalIndicator && rgb == GraphemeBreak::RegionalIndicator {
            let len = m.input.subject.len();
            // (`m.state.ri_run.filter(|r| r.floor == m.floor && r.len == len)`.)
            let known = match m.state.ri_run {
                Some(r) => {
                    if r.floor == m.floor && r.len == len {
                        Some(r)
                    } else {
                        None
                    }
                },
                None => None,
            };
            let (count, run) = regional_indicators_before(&*m, left, known)?;
            m.state.ri_run = run;
            proof {
                // VS-X-b: what the machine's frames carry (`Machine::kept_core`).
                reveal(ri_fits);
                if sound {
                    assert(ri_sound(&*m));
                }
                assert(ri_sound(old(m)) ==> ri_sound(&*m));
                assert(m.kept_cfg(old(m)));
            }
            if count % 2 != 0 {
                break;
            }
        }
        was_ep_zwj = lgb == GraphemeBreak::ExtendedPictographic && rgb == GraphemeBreak::Zwj;
        // Extend after Extended_Pictographic keeps the left property, so
        // any number of them may precede a ZWJ.
        if rgb != GraphemeBreak::Extend || lgb != GraphemeBreak::ExtendedPictographic {
            lgb = rgb;
        }
        left = end;
        end = end.checked_add(len).ok_or(INTERNAL)?;
        proof {
            if sound {
                // The step taken is the spec walk's next one.
                assert(walk_next(s, wf, utf, cur) == Some(
                    Walk { left: left as int, end: end as int, lgb, wez: was_ep_zwj },
                ));
            }
        }
    }
    proof {
        if sound {
            assert(walk_last(s, wf, utf, Walk { left: left as int, end: end as int, lgb, wez: was_ep_zwj }) == Walk {
                left: left as int,
                end: end as int,
                lgb,
                wez: was_ep_zwj,
            });
        }
    }
    m.advance(end.checked_sub(pos).ok_or(INTERNAL)?)
}

/// The number of consecutive Regional_Indicator characters that end at
/// `pos`, and the run the count saw, for the next count to start from.
/// Upstream walks back over the whole run each time, so a `\X` repeat over
/// a run of n of them costs n², and so does an unanchored search that tries
/// each start in the run (#445). `known` is a run an earlier walk of this
/// match call read over the same floor
/// ([`MatchState::ri_run`](super::stack::MatchState)). Every character
/// boundary in it ends a known count, so the walk stops at the first one it
/// reaches: at once when `pos` is inside the run. The walk records nothing
/// in the inspected range, as upstream's `extuni` reads the run back with
/// plain pointer reads and leaves `start_used_ptr` alone (#600).
fn regional_indicators_before<U: CodeUnit>(
    m: &Machine<'_, '_, U>,
    pos: usize,
    known: Option<RiRun>,
) -> (r: Result<(usize, Option<RiRun>), i32>)
    requires
        m.window(),
    ensures
        // GB1: the count is `ri_before`'s, and the run a sound cache, when
        // `known` is one.
        pos <= m.input.subject@.len() && run_fits(m, known) ==> (r matches Ok((count, run)) ==> count == ri_before(
            m.input.subject@,
            m.floor as int,
            m.prog.utf,
            pos as int,
        ) && run_fits(m, run)),
        // VS-X-b: no error; the count is at most one a unit from the
        // position down.
        r is Ok,
{
    let ghost s = m.input.subject@;
    let ghost wf = m.floor as int;
    let ghost utf = m.prog.utf;
    let ghost on = pos <= s.len() && run_fits(m, known);
    let top = pos;
    let mut at = pos;
    let mut count = 0usize;
    // The width of the Regional_Indicators read so far, and whether they
    // all had it (a run of valid ones does: each is one width per unit size).
    let mut width = 0usize;
    let mut uniform = true;
    // (A `while let Some((c, len)) = char_ending(m, at)` loop.) `char_ending`
    // reads only a character that ends at `at`, so `at - len` is where it
    // starts; the one `at` is inside, after a `\C`, is `\b`'s alone
    // (`Machine::boundary_char_before`).
    loop
        invariant
            m.window(),
            top == pos,
            s == m.input.subject@ && wf == m.floor as int && utf == m.prog.utf,
            on == (pos <= s.len() && run_fits(m, known)),
            at <= top,
            count <= top - at,
            on ==> ri_before(s, wf, utf, top as int) == count + ri_before(s, wf, utf, at as int),
            on && uniform ==> (width == 0 <==> count == 0) && top == at + count * width,
            on && uniform ==> forall|j: int|
                0 <= j <= count ==> #[trigger] ri_before(s, wf, utf, at + j * width) == ri_before(s, wf, utf, at as int) + j,
        ensures
            on ==> ri_before(s, wf, utf, at as int) == 0,
        decreases at,
    {
        if let Some(r) = known {
            if let Some(n) = r.count_at(at) {
                proof {
                    if on {
                        lemma_known_count(m, r, at as int, n as int);
                    }
                    // VS-X-b: `n` is at most `at`, a width of at least
                    // one for each, so the sum stays within `top`.
                    if at > r.start {
                        assert(n * r.width >= n) by (nonlinear_arith)
                            requires
                                r.width >= 1,
                                n >= 0,
                        ;
                    }
                    assert(count + n <= top);
                }
                let total = count.checked_add(n).ok_or(INTERNAL)?;
                // The characters read above the run extend it when they
                // have its width.
                let run = if uniform && (width == 0 || r.width == 0 || width == r.width) {
                    Some(RiRun {
                        end: if top > r.end {
                            top
                        } else {
                            r.end
                        },
                        width: if r.width == 0 {
                            width
                        } else {
                            r.width
                        },
                        ..r
                    })
                } else {
                    None
                };
                proof {
                    if on {
                        if let Some(u) = run {
                            lemma_extend_run(
                                m,
                                r,
                                at as int,
                                n as int,
                                count as int,
                                width as int,
                                top as int,
                                u,
                            );
                        }
                    }
                }
                return Ok((total, run));
            }
        }
        let ghost at0 = at;
        let (c, len) = match char_ending(m, at) {
            Some(cl) => cl,
            None => {
                proof {
                    lemma_ri_unfold(s, wf, utf, at as int);
                }
                break;
            },
        };
        proof {
            lemma_ri_unfold(s, wf, utf, at as int);
        }
        if grapheme_break(c) != GraphemeBreak::RegionalIndicator {
            break;
        }
        let ghost w0 = width;
        let ghost u0 = uniform;
        if width == 0 {
            width = len;
        } else if len != width {
            uniform = false;
        }
        count = count.checked_add(1).ok_or(INTERNAL)?;
        at = at.checked_sub(len).ok_or(INTERNAL)?;
        proof {
            if on && uniform {
                lemma_ri_step(s, wf, utf, at0 as int, len as int, (count - 1) as int, w0 as int, top as int);
            }
        }
    }
    let run = if uniform {
        Some(RiRun {
            floor: m.floor,
            len: m.input.subject.len(),
            start: at,
            end: top,
            width,
            reach: None,
        })
    } else {
        None
    };
    proof {
        if on {
            if let Some(u) = run {
                lemma_fresh_run(m, at as int, count as int, width as int, top as int, u);
            }
        }
    }
    Ok((count, run))
}

/// `run` is a sound Regional_Indicator cache ([`ri_run_ok`]) for `m`'s
/// window, keyed by its floor and length as `ext_grapheme` looks it up.
pub(crate) open spec fn run_fits<U: CodeUnit>(m: &Machine<'_, '_, U>, run: Option<RiRun>) -> bool {
    run matches Some(u) ==> u.floor == m.floor && u.len == m.input.subject@.len() && ri_run_ok(m.whole@, m.prog.utf, u)
}

/// `m`'s Regional_Indicator cache is sound (`ri_run` keeps the runs
/// `regional_indicators_before` returns; any other match state starts
/// without one): [`ri_fits`] over the fields it reads.
pub(crate) open spec fn ri_sound<U: CodeUnit>(m: &Machine<'_, '_, U>) -> bool {
    ri_fits(m.state.ri_run, m.whole@, m.prog.utf)
}

/// A Regional_Indicator cache `run` is sound for the subject `whole` in
/// mode `utf` (`cluster::ri_run_ok`), or there is none. Over the fields
/// alone, and opaque, so that `Machine::kept_core` carries [`ri_sound`]
/// through every step and backtrack (VS-X-b, #1668) without unfolding it:
/// a machine with the same cache, subject and program keeps it.
#[verifier::opaque]
pub(crate) open spec fn ri_fits<U: CodeUnit>(run: Option<RiRun>, whole: Seq<U>, utf: bool) -> bool {
    run matches Some(u) ==> u.len <= whole.len() && ri_run_ok(whole, utf, u)
}

/// No cache is a sound one (VS-X-b): each match call starts with none.
pub(crate) proof fn lemma_ri_fits_none<U: CodeUnit>(whole: Seq<U>, utf: bool)
    ensures
        ri_fits(None::<RiRun>, whole, utf),
{
    reveal(ri_fits);
}

/// What a lone `\X` did from `a`, ending as `b` with `r` (VS-X-b, #1668),
/// as the state model's run induction takes it: no error; on or
/// backtracking; nothing the state model reads changed but the position
/// (`Machine::kept_cfg`), the budget, `pushed` and the open lookaround
/// kept, so no match call charged; backtracking at the same position exactly where no cluster
/// starts (`cluster::cluster_end`, over the window from its floor); and,
/// with a sound cache, on at the cluster's end, the cache kept sound (GB1).
pub(crate) open spec fn xg_stepped<'a, 's, U: CodeUnit>(
    a: &Machine<'a, 's, U>,
    b: &Machine<'a, 's, U>,
    r: Result<Step, i32>,
) -> bool {
    &&& r is Ok
    &&& r->Ok_0 is Next || r->Ok_0 is Fail
    &&& *b.budget == *a.budget
    &&& b.pushed == a.pushed
    &&& b.state.open_look == a.state.open_look
    &&& a.pos <= b.pos
    &&& b.kept_cfg(a)
    &&& r->Ok_0 is Fail ==> b.pos == a.pos && cluster_end(a.input.subject@, a.floor as int, a.prog.utf, a.pos as int) is None
    &&& r->Ok_0 is Next && ri_sound(a) ==> cluster_end(a.input.subject@, a.floor as int, a.prog.utf, a.pos as int) == Some(
        b.pos as int,
    )
    &&& ri_sound(a) ==> ri_sound(b)
}

/// What a lone `\R` did from `a`, ending as `b` with `r` (VS-R, #1783),
/// as the state model's run induction takes it: no error; on or
/// backtracking; nothing the state model reads changed but the position
/// (`Machine::kept_cfg`), the budget, `pushed` and the open lookaround
/// kept, so no match call charged; on where `spec::nl_end` ends, and
/// backtracking at the same position exactly where it ends nowhere.
pub(crate) open spec fn nl_stepped<'a, 's, U: CodeUnit>(
    a: &Machine<'a, 's, U>,
    b: &Machine<'a, 's, U>,
    r: Result<Step, i32>,
) -> bool {
    &&& r is Ok
    &&& r->Ok_0 is Next || r->Ok_0 is Fail
    &&& *b.budget == *a.budget
    &&& b.pushed == a.pushed
    &&& b.state.open_look == a.state.open_look
    &&& a.pos <= b.pos
    &&& b.kept_cfg(a)
    &&& r->Ok_0 is Fail ==> b.pos == a.pos && super::spec::nl_end(a.input.subject@, a.prog.utf, a.prog.bsr, a.pos as int) is None
    &&& r->Ok_0 is Next ==> super::spec::nl_end(a.input.subject@, a.prog.utf, a.prog.bsr, a.pos as int) == Some(b.pos as int)
}

/// What a sound run counts at a boundary in it is [`ri_before`]'s count.
proof fn lemma_known_count<U: CodeUnit>(m: &Machine<'_, '_, U>, r: RiRun, at: int, n: int)
    requires
        m.window(),
        run_fits(m, Some(r)),
        r.start <= at <= r.end,
        at == r.start ==> n == 0,
        at > r.start ==> r.width > 0 && at == r.start + n * r.width,
    ensures
        ri_before(m.input.subject@, m.floor as int, m.prog.utf, at) == n,
{
    assert(m.whole@.subrange(0, r.len as int) == m.input.subject@);
    if at > r.start {
        assert(n > 0) by (nonlinear_arith)
            requires
                at > r.start,
                at == r.start + n * r.width,
                r.width > 0,
        ;
    }
}

/// One more Regional_Indicator, `len` units ending at `at`, read back by
/// `regional_indicators_before`: its loop invariant at `at - len`.
proof fn lemma_ri_step<U: CodeUnit>(s: Seq<U>, wf: int, utf: bool, at: int, len: int, count: int, width: int, top: int)
    requires
        1 <= len <= at,
        ri_before(s, wf, utf, at) == 1 + ri_before(s, wf, utf, at - len),
        0 <= count,
        width == 0 <==> count == 0,
        top == at + count * width,
        width == 0 || width == len,
        forall|j: int| 0 <= j <= count ==> #[trigger] ri_before(s, wf, utf, at + j * width) == ri_before(s, wf, utf, at) + j,
    ensures
        top == (at - len) + (count + 1) * len,
        forall|j: int|
            0 <= j <= count + 1 ==> #[trigger] ri_before(s, wf, utf, (at - len) + j * len) == ri_before(s, wf, utf, at - len) + j,
{
    if count == 0 {
        assert(top == at);
    }
    assert(top == (at - len) + (count + 1) * len) by (nonlinear_arith)
        requires
            top == at + count * width,
            width == 0 ==> count == 0,
            width == 0 || width == len,
    ;
    assert forall|j: int| 0 <= j <= count + 1 implies #[trigger] ri_before(s, wf, utf, (at - len) + j * len) == ri_before(
        s,
        wf,
        utf,
        at - len,
    ) + j by {
        if j >= 1 {
            assert((at - len) + j * len == at + (j - 1) * len) by (nonlinear_arith);
            if count >= 1 {
                assert(ri_before(s, wf, utf, at + (j - 1) * width) == ri_before(s, wf, utf, at) + (j - 1));
            } else {
                assert((j - 1) * len == 0) by (nonlinear_arith)
                    requires
                        j == 1,
                ;
            }
        } else {
            assert(j * len == 0) by (nonlinear_arith)
                requires
                    j == 0,
            ;
        }
    }
}

/// The run `regional_indicators_before` read from scratch, from `at` (where
/// none end) to `top`, is a sound cache.
proof fn lemma_fresh_run<U: CodeUnit>(m: &Machine<'_, '_, U>, at: int, count: int, width: int, top: int, u: RiRun)
    requires
        m.window(),
        0 <= at <= top <= m.input.subject@.len(),
        0 <= count,
        ri_before(m.input.subject@, m.floor as int, m.prog.utf, at) == 0,
        width == 0 <==> count == 0,
        top == at + count * width,
        forall|j: int|
            0 <= j <= count ==> #[trigger] ri_before(m.input.subject@, m.floor as int, m.prog.utf, at + j * width)
                == ri_before(m.input.subject@, m.floor as int, m.prog.utf, at) + j,
        u.floor == m.floor,
        u.len == m.input.subject@.len(),
        u.start == at,
        u.end == top,
        u.width == width,
    ensures
        run_fits(m, Some(u)),
{
    let s = m.input.subject@;
    assert(m.whole@.subrange(0, u.len as int) == s);
    if width == 0 {
        assert(top == at);
    }
    if width > 0 {
        assert forall|k: int| 0 < k && u.start + k * u.width <= u.end implies #[trigger] ri_before(
            s,
            u.floor as int,
            m.prog.utf,
            u.start + k * u.width,
        ) == k by {
            assert(k <= count) by (nonlinear_arith)
                requires
                    at + k * width <= at + count * width,
                    width > 0,
            ;
        }
    }
}

/// A sound run that `regional_indicators_before` reached at `at`, `n` of
/// them ending there, extended by the `count` it read above, `width` units
/// each, up to `top`: still sound.
proof fn lemma_extend_run<U: CodeUnit>(
    m: &Machine<'_, '_, U>,
    r: RiRun,
    at: int,
    n: int,
    count: int,
    width: int,
    top: int,
    u: RiRun,
)
    requires
        m.window(),
        run_fits(m, Some(r)),
        r.start <= at <= r.end,
        at == r.start ==> n == 0,
        at > r.start ==> r.width > 0 && at == r.start + n * r.width,
        ri_before(m.input.subject@, m.floor as int, m.prog.utf, at) == n,
        at <= top <= m.input.subject@.len(),
        0 <= count,
        width == 0 <==> count == 0,
        top == at + count * width,
        forall|j: int|
            0 <= j <= count ==> #[trigger] ri_before(m.input.subject@, m.floor as int, m.prog.utf, at + j * width)
                == ri_before(m.input.subject@, m.floor as int, m.prog.utf, at) + j,
        width == 0 || r.width == 0 || width == r.width,
        u.floor == r.floor,
        u.len == r.len,
        u.start == r.start,
        u.end as int == if top > r.end {
            top
        } else {
            r.end as int
        },
        u.width as int == if r.width == 0 {
            width
        } else {
            r.width as int
        },
    ensures
        run_fits(m, Some(u)),
{
    let s = m.input.subject@;
    let wf = m.floor as int;
    let utf = m.prog.utf;
    assert(m.whole@.subrange(0, r.len as int) == s);
    if count == 0 {
        assert(top == at);
    }
    if u.width == 0 {
        assert(r.width == 0 && width == 0);
    }
    if u.width > 0 {
        assert forall|k: int| 0 < k && u.start + k * u.width <= u.end implies #[trigger] ri_before(
            s,
            u.floor as int,
            utf,
            u.start + k * u.width,
        ) == k by {
            if r.width == 0 {
                // The run was empty, at `at`; what was read above it is.
                assert(at == r.start && n == 0);
                assert(width > 0);
                assert(k <= count) by (nonlinear_arith)
                    requires
                        at + k * width <= at + count * width,
                        width > 0,
                ;
            } else if r.start + k * r.width > r.end {
                let w = r.width as int;
                assert(at == r.start + n * w) by (nonlinear_arith)
                    requires
                        at == r.start ==> n == 0,
                        at > r.start ==> at == r.start + n * w,
                        at >= r.start,
                ;
                assert(count > 0);
                let j = k - n;
                assert(r.start + k * w == at + j * w) by (nonlinear_arith)
                    requires
                        at == r.start + n * w,
                        j == k - n,
                ;
                assert(0 < j <= count) by (nonlinear_arith)
                    requires
                        at + j * w > r.end,
                        at <= r.end,
                        at + j * w <= at + count * w,
                        w > 0,
                ;
                assert(ri_before(s, wf, utf, at + j * width) == n + j);
            }
        }
    }
}

/// Where a greedy `\X` run ending at `pos` ends with one cluster fewer,
/// never below `floor`, where its minimum count ended: the boundary before
/// `pos` that [`ext_grapheme`]'s forward walk found, the run having been
/// taken cluster by cluster from `floor` or below (`Machine::item_back`).
///
/// It steps back from `pos` one character at a time and stops at the first
/// position `x` above `floor` that the forward walk breaks at, with `p` the
/// character that ends at `x` and `c` the one that starts there:
/// - [`joins`] does not join `p` and `c`. The forward walk tests its
///   carried left property, which is not `p`'s only after
///   Extended_Pictographic Extend*, and [`GB_TABLE`]'s Extend and
///   Extended_Pictographic rows are the same;
/// - `p` is ZWJ, `c` is Extended_Pictographic, and the characters before
///   `p` are not Extended_Pictographic Extend* with the
///   Extended_Pictographic at or above `floor` ([`ep_extends_before`]; the
///   forward walk's `was_ep_zwj`). No boundary falls inside such a
///   sequence, so where it starts at or above `floor` it is in `p`'s
///   cluster;
/// - both are Regional_Indicators and the run of them that ends at `x`,
///   counted back to the window's floor as [`regional_indicators_before`]
///   counts it, is even.
///
/// The Regional_Indicator count is known without counting where `pos`
/// sits between two of them: `pos` is a boundary of the forward walk, so
/// the run that ends there is even, and each one stepped back over flips
/// that. It is counted ([`regional_indicators_ending`]) only where the run
/// of them ends at `pos`, so once for a run of give-backs into a run of
/// them: the give-backs after the first start between two. A run of
/// give-backs over n clusters reads the characters it steps back over
/// (an Extend run before a ZWJ twice) and the one at `pos`, plus one count
/// of the Regional_Indicator run it reaches the end of.
///
/// libpcre2 10.49 (pcre2_match.c, `OP_EXTUNI` in a maximizing repeat)
/// steps back over every character its pairwise table joins instead, so
/// it gives back a Regional_Indicator run, or a ZWJ and the
/// Extended_Pictographic after it, in one step (#1331).
///
/// It reads what the forward run read, the characters in `[m.floor, pos)`
/// and the one that starts at `pos`, so it records nothing. Where the
/// character that ends at `pos` cannot be read, which only an unchecked
/// invalid subject can give, it gives back one character as
/// `Machine::give_back` does for other items; where an earlier one cannot,
/// it stops there.
///
/// Verus proves (GB1, `vm/cluster.rs`) that where `pos` is a boundary of
/// the clusters taken from `floor`, in a window valid from its floor with
/// `floor` not inside a character (`cluster_run`), it returns the boundary
/// before `pos` (`prev_bnd`).
///
/// Not inlined, so that the give-back loops it is called from keep their
/// size for the other items.
#[inline(never)]
#[verifier::spinoff_prover]
pub(crate) fn cluster_back<U: CodeUnit>(m: &Machine<'_, '_, U>, pos: usize, floor: usize) -> (r: usize)
    requires
        floor < pos,
    ensures
        floor <= r < pos,
        // GB1: from a boundary of the run's forward walk, the boundary
        // before it.
        cluster_run(m.input.subject@, m.floor as int, m.prog.utf, floor as int, pos as int) ==> r == prev_bnd(
            m.input.subject@,
            m.floor as int,
            m.prog.utf,
            floor as int,
            pos as int,
        ),
        // GB1 item 15 (#1356): in every window, the backward walk the
        // state model gives back by (`cluster::xback`).
        r == xback(m.input.subject@, m.floor as int, m.prog.utf, floor as int, pos as int),
{
    let ghost s = m.input.subject@;
    let ghost wf = m.floor as int;
    let ghost utf = m.prog.utf;
    let ghost fl = floor as int;
    let ghost on = cluster_run(s, wf, utf, fl, pos as int);
    let ghost xb = xback(s, wf, utf, fl, pos as int);
    proof {
        if on {
            lemma_back_start(s, wf, utf, fl, pos as int);
        }
    }
    let (cv, clen) = match char_ending(m, pos) {
        Some(cl) => cl,
        None => {
            let b = back_char(m.input.subject, pos - 1, floor);
            return if b < floor {
                floor
            } else {
                b
            };
        },
    };
    if clen >= pos - floor {
        return floor;
    }
    let mut x = pos - clen;
    let mut cgb = grapheme_break(cv);
    // Whether the run of Regional_Indicators that ends at `x` is even,
    // where that is known.
    let mut ri_even: Option<bool> = if cgb == GraphemeBreak::RegionalIndicator && starts_regional_indicator(m, pos) {
        Some(false)
    } else {
        None
    };
    loop
        invariant
            floor < x < pos,
            s == m.input.subject@ && wf == m.floor as int && utf == m.prog.utf && fl == floor as int,
            on == cluster_run(s, wf, utf, fl, pos as int),
            on ==> back_at(s, wf, utf, fl, pos as int, x as int, cgb, ri_even),
            xb == xback(s, wf, utf, fl, pos as int),
            xb == xback_loop(s, wf, utf, fl, x as int, cgb, ri_even),
            pos <= s.len(),
        decreases x,
    {
        let ghost b = prev_bnd(s, wf, utf, fl, pos as int);
        proof {
            if on {
                lemma_back_turn(s, wf, utf, fl, pos as int, x as int, cgb, ri_even);
            }
        }
        let (pv, plen) = match char_ending(m, x) {
            Some(cl) => cl,
            None => return x,
        };
        let pgb = grapheme_break(pv);
        if !joins(pgb, cgb) {
            return x;
        }
        if pgb == GraphemeBreak::Zwj && cgb == GraphemeBreak::ExtendedPictographic && !ep_extends_before(m, x - plen, floor) {
            return x;
        }
        if pgb == GraphemeBreak::RegionalIndicator && cgb == GraphemeBreak::RegionalIndicator {
            let even = match ri_even {
                Some(e) => e,
                None => {
                    let k = regional_indicators_ending(m, x);
                    proof {
                        assert(k & 1 == 0 <==> k % 2 == 0) by (bit_vector);
                    }
                    k & 1 == 0
                },
            };
            if even {
                return x;
            }
            ri_even = Some(!even);
        } else {
            ri_even = None;
        }
        proof {
            assert(on ==> x != b);
        }
        if plen >= x - floor {
            return floor;
        }
        x -= plen;
        cgb = pgb;
    }
}

/// The character that ends at `x` and its length, as `Machine::char_before`
/// reads it, without recording the read: `None` at or below the window's
/// floor, or where no character ends at `x`.
fn char_ending<U: CodeUnit>(m: &Machine<'_, '_, U>, x: usize) -> (r: Option<(u32, usize)>)
    ensures
        r matches Some((_, len)) ==> 1 <= len && m.floor + len <= x,
        x <= m.input.subject@.len() ==> opt_len(r) == char_before_spec(m.input.subject@, m.floor as int, m.prog.utf, x as int),
        x > m.input.subject@.len() ==> r is None,
{
    proof {
        reveal(char_before_spec);
    }
    if x <= m.floor {
        return None;
    }
    let s = m.input.subject;
    let u = match s.get(x - 1) {
        Some(&u) => u,
        None => return None,
    };
    if !m.prog.utf || u.is_single() {
        return Some((u.value(), 1));
    }
    decode_before(suffix(s, m.floor)?, x - m.floor)
}

/// The character that starts at `x` is a Regional_Indicator, as
/// `Machine::char_at` reads it, without recording the read.
fn starts_regional_indicator<U: CodeUnit>(m: &Machine<'_, '_, U>, x: usize) -> (r: bool)
    ensures
        r == (char_at_spec(m.input.subject@, m.prog.utf, x as int) matches Some((c, _)) && gb_of(c)
            == GraphemeBreak::RegionalIndicator),
{
    proof {
        reveal(char_at_spec);
    }
    let s = m.input.subject;
    let c = match s.get(x) {
        Some(&u) => {
            if !m.prog.utf || u.is_single() {
                u.value()
            } else {
                match decode(s, x) {
                    Ok(Some((c, _))) => c,
                    _ => return false,
                }
            }
        },
        None => return false,
    };
    grapheme_break(c) == GraphemeBreak::RegionalIndicator
}

/// The characters before `y` end in Extended_Pictographic Extend*, the
/// Extended_Pictographic at or above `floor`.
fn ep_extends_before<U: CodeUnit>(m: &Machine<'_, '_, U>, y: usize, floor: usize) -> (r: bool)
    ensures
        y <= m.input.subject@.len() ==> r == epx(m.input.subject@, m.floor as int, m.prog.utf, y as int, floor as int),
{
    let mut at = y;
    loop
        invariant
            at <= y,
            y <= m.input.subject@.len() ==> epx(m.input.subject@, m.floor as int, m.prog.utf, y as int, floor as int)
                == epx(m.input.subject@, m.floor as int, m.prog.utf, at as int, floor as int),
        decreases at,
    {
        proof {
            lemma_epx_unfold(m.input.subject@, m.floor as int, m.prog.utf, at as int, floor as int);
        }
        if at <= floor {
            return false;
        }
        let (c, len) = match char_ending(m, at) {
            Some(cl) => cl,
            None => return false,
        };
        if len > at - floor {
            return false;
        }
        let g = grapheme_break(c);
        if g == GraphemeBreak::ExtendedPictographic {
            return true;
        }
        if g != GraphemeBreak::Extend {
            return false;
        }
        at -= len;
    }
}

/// The number of consecutive Regional_Indicators that end at `x`, back to
/// the window's floor: [`regional_indicators_before`]'s count, without
/// recording the reads.
fn regional_indicators_ending<U: CodeUnit>(m: &Machine<'_, '_, U>, x: usize) -> (r: usize)
    ensures
        r <= x,
        x <= m.input.subject@.len() ==> r == ri_before(m.input.subject@, m.floor as int, m.prog.utf, x as int),
{
    let mut y = x;
    let mut count = 0usize;
    loop
        invariant
            y <= x,
            count <= x - y,
            x <= m.input.subject@.len() ==> count + ri_before(m.input.subject@, m.floor as int, m.prog.utf, y as int)
                == ri_before(m.input.subject@, m.floor as int, m.prog.utf, x as int),
        decreases y,
    {
        let (c, len) = match char_ending(m, y) {
            Some(cl) => cl,
            None => return count,
        };
        if grapheme_break(c) != GraphemeBreak::RegionalIndicator {
            return count;
        }
        count += 1;
        y -= len;
    }
}

/// The case options a caseless backreference uses (upstream's
/// `REFI_FLAG_*`).
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub(crate) struct CaseOpts {
    /// `PCRE2_EXTRA_CASELESS_RESTRICT`: ASCII and non-ASCII characters
    /// never match each other.
    pub(crate) restrict: bool,
    /// `PCRE2_EXTRA_TURKISH_CASING` (ignored under `restrict`, as
    /// upstream does).
    pub(crate) turkish: bool,
}

impl CaseOpts {
    /// The options from the program's extra options. A reference under an
    /// inline `(?r)` carries its own ([`Inst::BackrefCaseless`]).
    pub(crate) fn of<U>(prog: &Program<U>) -> (r: CaseOpts)
        ensures
            r == CaseOpts::spec_from_extra(prog.extra_options),
    {
        CaseOpts::from_extra(prog.extra_options)
    }

    /// [`CaseOpts::from_extra`], for specifications.
    pub(crate) open spec fn spec_from_extra(extra: u32) -> CaseOpts {
        let restrict = extra & options::EXTRA_CASELESS_RESTRICT != 0;
        CaseOpts { restrict, turkish: extra & options::EXTRA_TURKISH_CASING != 0 && !restrict }
    }

    /// The options from `PCRE2_EXTRA_*` bits.
    pub(crate) fn from_extra(extra: u32) -> (r: CaseOpts)
        ensures
            r == CaseOpts::spec_from_extra(extra),
    {
        let restrict = extra & options::EXTRA_CASELESS_RESTRICT != 0;
        let turkish = extra & options::EXTRA_TURKISH_CASING != 0;
        CaseOpts { restrict, turkish: turkish && !restrict }
    }
}

/// Upstream's `UCD_FOLD_I_TURKISH`: U+0130 folds to `i`, `I` to U+0131.
fn fold_turkish_i(c: u32) -> (r: u32)
    ensures
        r == (if c == 0x0130 { 0x69 } else if c == 0x49 { 0x0131 } else { c }),
{
    match c {
        0x0130 => 0x69,
        0x49 => 0x0131,
        _ => c,
    }
}

/// True if subject character `c` matches reference character `d`
/// caselessly in UTF or UCP mode (upstream's `match_ref`): equal, `d`'s
/// other case, or in `d`'s caseless set: `spec::caseless_eq_spec`
/// (VS-ref-iU).
fn caseless_eq(c: u32, d: u32, opts: CaseOpts) -> (r: bool)
    ensures
        r == caseless_eq_spec(c, d, opts),
{
    if opts.turkish && case::is_turkish_i(d) {
        return fold_turkish_i(c) == fold_turkish_i(d);
    }
    if c == d || case::other_case(d) == Some(c) {
        return true;
    }
    match case::caseless_set(d) {
        // Under CASELESS_RESTRICT, sets that start with an ASCII
        // character are ignored. (A `match` on `<[u32]>::first`, which
        // vstd specifies, rather than `Option::is_some_and`, which it
        // does not.)
        Some(set) => !(opts.restrict && match set.first() {
            Some(&f) => f < 128,
            None => false,
        }) && set.contains(&c),
        None => false,
    }
}

/// The character at `pos` of the whole subject `whole` (not narrowed by
/// `(*scan_substring:)`) and its length; `None` at the end.
fn whole_char_at<U: CodeUnit>(whole: &[U], utf: bool, pos: usize) -> (r: Result<Option<(u32, usize)>, i32>)
    ensures
        r matches Ok(Some((_, len))) ==> 1 <= len && pos + len <= whole@.len(),
        r is Ok,
        r matches Ok(x) ==> opt_len(x) == char_at_spec(whole@, utf, pos as int),
{
    proof {
        reveal(char_at_spec);
    }
    let Some(&u) = whole.get(pos) else {
        return Ok(None);
    };
    if !utf || u.is_single() {
        return Ok(Some((u.value(), 1)));
    }
    decode(whole, pos)
}

/// Compares the subject at `pos` caselessly with the text `start..end` (a
/// captured group, read from the whole subject even inside
/// `(*scan_substring:)`): the end of the matching subject text, or `None`. In
/// UTF and UCP modes the comparison is per character through the caseless
/// sets, so the two lengths can differ; otherwise it is per code unit
/// through the character tables' lower-case map. Invalid UTF on either
/// side never matches. Running out of subject is no match, and a partial
/// match ([`Machine::end_reached`]) when what is left matches.
pub(crate) fn caseless_backref<U: CodeUnit>(
    m: &mut Machine<'_, '_, U>,
    start: usize,
    end: usize,
    pos: usize,
    opts: CaseOpts,
) -> (r: Result<Option<usize>, i32>)
    requires
        old(m).window(),
    ensures
        final(m).inspected_only(old(m)),
        r matches Ok(Some(e)) ==> pos <= e <= old(m).input.subject@.len(),
        // VS-ref-i: outside UTF and UCP mode, the unit-by-unit compare
        // through the tables' lower-case map that `spec::refi_end_c` reads.
        ref_fold_ok(*old(m).prog) && start <= end <= old(m).whole@.len() && r is Ok ==> (r matches Ok(Some(_))) == literal_i_spec(
            old(m).prog.tables@,
            old(m).input.subject@,
            pos as int,
            old(m).whole@.subrange(start as int, end as int),
        ) && (r matches Ok(Some(e)) ==> e == pos + (end - start)),
        // VS-ref-iU: in UTF or UCP mode, the character-by-character walk
        // up to Unicode case folding under `opts` that `spec::refu_end_c`
        // reads.
        !ref_fold_ok(*old(m).prog) && start <= end <= old(m).whole@.len() && r is Ok ==> opt_int(r->Ok_0)
            == refu_walk(
            old(m).prog.utf,
            old(m).whole@,
            old(m).input.subject@,
            start as int,
            end as int,
            pos as int,
            opts,
        ),
        r matches Err(e) ==> e == codes::ERROR_INTERNAL,
{
    proof {
        lemma_inspected_chain(&*m, &*m, &*m);
        reveal(literal_i_spec);
        reveal(refu_walk);
    }
    let subject = m.subject();
    let whole = m.whole;
    if start > end || end > whole.len() || pos > subject.len() {
        return Err(INTERNAL);
    }
    let mut p = start;
    let mut e = pos;
    if m.prog.utf || m.prog.ucp {
        let ghost utf = old(m).prog.utf;
        while p < end
            invariant
                p <= end <= whole@.len(),
                pos <= e <= subject@.len(),
                subject == old(m).input.subject,
                m.window(),
                m.inspected_only(old(m)),
                !ref_fold_ok(*old(m).prog),
                m.whole@ == whole@,
                m.prog.utf == utf,
                m.input.subject@ == subject@,
                start <= p,
                refu_walk(utf,whole@, subject@, start as int, end as int, pos as int, opts) == refu_walk(
                    utf,
                    whole@,
                    subject@,
                    p as int,
                    end as int,
                    e as int,
                    opts,
                ),
            decreases end - p,
        {
            proof {
                reveal(refu_walk);
            }
            // (`let Some((d, dlen)) = whole_char_at(..)? else`.)
            let (d, dlen) = match whole_char_at(m.whole, m.prog.utf, p)? {
                Some(x) => x,
                None => return Ok(None),
            };
            p = p.checked_add(dlen).ok_or(INTERNAL)?;
            if p > end {
                return Ok(None);
            }
            let (c, clen) = match m.char_at(e)? {
                Some(x) => x,
                None => return Ok(None),
            };
            if !caseless_eq(c, d, opts) {
                return Ok(None);
            }
            e = e.checked_add(clen).ok_or(INTERNAL)?;
        }
        return Ok(Some(e));
    }
    let tables = &m.prog.tables;
    let len = end - start;
    let want = match units_at(whole, start, end) {
        Some(w) => w,
        None => return Err(INTERNAL),
    };
    let stop = pos.checked_add(len).ok_or(INTERNAL)?;
    let have_end = if stop < subject.len() {
        stop
    } else {
        subject.len()
    };
    let have = match units_at(subject, pos, have_end) {
        Some(h) => h,
        None => return Err(INTERNAL),
    };
    // (`want.iter().zip(have).all(..)` through the lower-case map.)
    let mut same = true;
    let mut i = 0;
    let ghost t = m.prog.tables@;
    while i < want.len() && i < have.len()
        invariant_except_break
            same,
        invariant
            i <= want@.len(),
            i <= have@.len(),
            t == tables@,
            forall|j: int|
                0 <= j < i ==> lower_unit_spec(t, #[trigger] want@[j].spec_value()) == lower_unit_spec(t, have@[j].spec_value()),
        ensures
            same ==> forall|j: int|
                0 <= j < i ==> lower_unit_spec(t, #[trigger] want@[j].spec_value()) == lower_unit_spec(t, have@[j].spec_value()),
            same ==> i == want@.len() || i == have@.len(),
            !same ==> i < want@.len() && i < have@.len() && lower_unit_spec(t, want@[i as int].spec_value())
                != lower_unit_spec(t, have@[i as int].spec_value()),
        decreases want@.len() - i,
    {
        if lower_unit(tables, want[i].value()) != lower_unit(tables, have[i].value()) {
            same = false;
            break;
        }
        i += 1;
    }
    proof {
        if !same {
            // The pair at `i` differs.
            assert(want@[i as int] == whole@[start + i]);
            assert(have@[i as int] == subject@[pos + i]);
            assert(!literal_i_spec(t, subject@, pos as int, whole@.subrange(start as int, end as int)));
        } else if stop <= subject.len() {
            assert forall|j: int| 0 <= j < len implies lower_unit_spec(
                t,
                #[trigger] whole@.subrange(start as int, end as int)[j].spec_value(),
            ) == lower_unit_spec(t, subject@[pos + j].spec_value()) by {
                assert(want@[j] == whole@.subrange(start as int, end as int)[j]);
                assert(have@[j] == subject@[pos + j]);
            }
        }
    }
    if stop > subject.len() {
        if same {
            m.end_reached(subject.len());
        }
        return Ok(None);
    }
    if same {
        Ok(Some(stop))
    } else {
        Ok(None)
    }
}

/// `v` through the character tables' lower-case map, when it is below 256.
#[inline(always)]
fn lower_unit(tables: &Tables, v: u32) -> (r: u32)
    ensures
        r == lower_unit_spec(tables@, v),
{
    match u8::try_from(v) {
        Ok(b) => u32::from(tables.lower(b)),
        Err(_) => v,
    }
}

} // verus!

#[cfg(test)]
mod tests {
    use super::*;
    use crate::budget::Budget;
    use crate::vm::exec::{Bounds, Input};
    use crate::vm::stack::MatchState;

    /// Runs `f` with a machine over `subject` for `prog`.
    fn with_machine<R>(
        prog: &Program<u8>,
        subject: &[u8],
        f: impl FnOnce(&mut Machine<'_, '_, u8>) -> R,
    ) -> R {
        let input = Input::new(subject, 0);
        let mut state = MatchState::new();
        let mut budget = Budget::default();
        let mut m = Machine::new(
            prog,
            &[],
            &[],
            &[],
            input,
            &Bounds::default(),
            &mut state,
            &mut budget,
            None,
        )
        .unwrap_or_else(|e| panic!("error {e}"));
        f(&mut m)
    }

    fn utf_prog() -> Program<u8> {
        let mut p = Program::new(vec![Inst::Match], 0);
        p.utf = true;
        p
    }

    fn backref(prog: &Program<u8>, subject: &str, split: usize, opts: CaseOpts) -> Option<usize> {
        // The reference is subject[..split]; compare it at `split`.
        with_machine(prog, subject.as_bytes(), |m| {
            caseless_backref(m, 0, split, split, opts)
        })
        .unwrap_or_else(|e| panic!("error {e}"))
    }

    #[test]
    fn decode_window_matches_the_decoder() {
        let s = "a\u{e9}\u{20ac}\u{1f600}".as_bytes();
        assert_eq!(decode(s, 0), Ok(Some((0x61, 1))));
        assert_eq!(decode(s, 1), Ok(Some((0xe9, 2))));
        assert_eq!(decode(s, 3), Ok(Some((0x20ac, 3))));
        assert_eq!(decode(s, 6), Ok(Some((0x1f600, 4))));
        assert_eq!(decode(s, 10), Ok(None));
        assert_eq!(decode_before(s, 10), Some((0x1f600, 4)));
        assert_eq!(decode_before(s, 6), Some((0x20ac, 3)));
        assert_eq!(decode_before(s, 3), Some((0xe9, 2)));
        assert_eq!(decode_before(s, 1), Some((0x61, 1)));
        assert_eq!(decode_before(s, 0), None);
        // Inside a character, and past the end.
        assert_eq!(decode(s, 2), Ok(None));
        assert_eq!(decode_before(s, 2), None);
        assert_eq!(decode_before(s, 11), None);
    }

    // #788: only `\b` reads the character a `\C` split. `char_before` keeps
    // reading only a character that ends at the position, which the
    // Regional_Indicator walk relies on when it steps back by its length.
    #[test]
    fn char_before_reads_no_split_character() {
        let prog = utf_prog();
        let s = "\u{e9}\u{20ac}\u{1f600}".as_bytes();
        for (pos, before, boundary) in [
            (0, None, None),
            (1, None, Some((0xe9, 1))),
            (2, Some((0xe9, 2)), Some((0xe9, 2))),
            (3, None, Some((0x20ac, 1))),
            (4, None, Some((0x20ac, 2))),
            (5, Some((0x20ac, 3)), Some((0x20ac, 3))),
            (6, None, Some((0x1f600, 1))),
            (7, None, Some((0x1f600, 2))),
            (8, None, Some((0x1f600, 3))),
            (9, Some((0x1f600, 4)), Some((0x1f600, 4))),
        ] {
            with_machine(&prog, s, |m| {
                assert_eq!(m.char_before(pos), Ok(before), "char_before at {pos}");
                assert_eq!(
                    m.boundary_char_before(pos),
                    Ok(boundary),
                    "boundary_char_before at {pos}"
                );
            });
        }
        // Two Regional_Indicators, U+1F1E6 U+1F1E8: inside the second, the
        // walk counts none before the position; after it, both.
        let s = "\u{1f1e6}\u{1f1e8}".as_bytes();
        with_machine(&prog, s, |m| {
            assert_eq!(m.char_before(6), Ok(None));
            assert_eq!(m.boundary_char_before(6), Ok(Some((0x1f1e8, 2))));
            assert_eq!(regional_indicators_before(m, 6, None).map(|r| r.0), Ok(0));
            assert_eq!(regional_indicators_before(m, 8, None).map(|r| r.0), Ok(2));
        });
    }

    // #123: upstream decodes an encoded surrogate (only possible with
    // PCRE2_NO_UTF_CHECK) as its code point.
    #[test]
    fn surrogates_decode_to_their_code_point() {
        for (s, c) in [(&b"\xed\xa0\x80"[..], 0xd800), (b"\xed\xbf\xbf", 0xdfff)] {
            assert_eq!(decode(s, 0), Ok(Some((c, 3))));
            assert_eq!(decode_before(s, 3), Some((c, 3)));
        }
        let s = b"a\xed\xb0\x80b";
        assert_eq!(decode(s, 1), Ok(Some((0xdc00, 3))));
        assert_eq!(decode_before(s, 4), Some((0xdc00, 3)));
        // Not a surrogate: U+D7FF, and a truncated form.
        assert_eq!(decode(b"\xed\x9f\xbf", 0), Ok(Some((0xd7ff, 3))));
        assert_eq!(decode(b"\xed\xa0", 0), Ok(None));
    }

    #[test]
    fn invalid_sequences_decode_to_nothing() {
        for bad in [
            &b"\x80"[..],
            b"\xc0\xaf",
            b"\xe0\x80\xaf",
            b"\xed\x9f",         // truncated U+D7xx
            b"\xf4\x90\x80\x80", // U+110000
            b"\xf8\x88\x80\x80\x80",
            b"\xff",
            b"\xe2\x82", // truncated
        ] {
            assert_eq!(decode(bad, 0), Ok(None), "{bad:x?}");
            assert_eq!(decode_before(bad, bad.len()), None, "{bad:x?}");
        }
    }

    #[test]
    fn out_of_range_code_points_never_panic() {
        let p = utf_prog();
        with_machine(&p, b"", |m| {
            for c in [0x11_0000, 0xd800, 0x7fff_ffff, u32::MAX] {
                for (kind, value) in [
                    (PropKind::Any, 0),
                    (PropKind::LetterCased, 0),
                    (PropKind::GeneralCategory, CategoryGroup::L as u16),
                    (PropKind::Category, GeneralCategory::Cn as u16),
                    (PropKind::Script, Script::Unknown as u16),
                    (PropKind::ScriptExtensions, Script::Greek as u16),
                    (PropKind::BidiClass, BidiClass::LeftToRight as u16),
                    (PropKind::Binary, BoolProp::Alphabetic as u16),
                    (PropKind::Xan, 0),
                    (PropKind::Xps, 0),
                    (PropKind::Xsp, 0),
                    (PropKind::Xwd, 0),
                    (PropKind::Xuc, 0),
                ] {
                    let item = ClassProp {
                        prop: Property { kind, value },
                        negated: false,
                    };
                    assert!(class_prop(m, &item, c).is_ok());
                }
                let _ = (
                    is_hspace(c),
                    is_vspace(c),
                    is_ucp_word(c),
                    grapheme_break(c),
                );
                assert!(!caseless_eq(c, 0x61, CaseOpts::default()));
                assert!(!caseless_eq(0x61, c, CaseOpts::default()));
            }
        });
    }

    #[test]
    fn bad_property_values_are_internal_errors() {
        for (kind, value) in [
            (PropKind::GeneralCategory, 7),
            (PropKind::Category, 30),
            (PropKind::Script, 1000),
            (PropKind::ScriptExtensions, 255),
            (PropKind::BidiClass, 23),
            (PropKind::Binary, u16::MAX),
        ] {
            assert_eq!(to_unicode(Property { kind, value }), Err(INTERNAL));
        }
    }

    #[test]
    fn caseless_backref_utf() {
        let p = utf_prog();
        let none = CaseOpts::default();
        // Sigma: all three forms are one caseless set.
        assert_eq!(backref(&p, "\u{3a3}\u{3c3}", 2, none), Some(4));
        assert_eq!(backref(&p, "\u{3c3}\u{3c2}", 2, none), Some(4));
        assert_eq!(backref(&p, "\u{3c2}\u{3a3}", 2, none), Some(4));
        // Different lengths: U+023A (2 bytes) and U+2C65 (3 bytes).
        assert_eq!(backref(&p, "\u{23a}\u{2c65}", 2, none), Some(5));
        assert_eq!(backref(&p, "\u{2c65}\u{23a}", 3, none), Some(5));
        // k, K and the Kelvin sign; CASELESS_RESTRICT keeps ASCII apart.
        assert_eq!(backref(&p, "k\u{212a}", 1, none), Some(4));
        assert_eq!(backref(&p, "\u{212a}K", 3, none), Some(4));
        let restrict = CaseOpts {
            restrict: true,
            turkish: false,
        };
        assert_eq!(backref(&p, "k\u{212a}", 1, restrict), None);
        assert_eq!(backref(&p, "\u{212a}k", 3, restrict), None);
        assert_eq!(backref(&p, "kK", 1, restrict), Some(2));
        assert_eq!(backref(&p, "ab", 1, none), None);
        // The subject runs out.
        assert_eq!(backref(&p, "ab", 2, none), None);
    }

    #[test]
    fn caseless_backref_turkish() {
        let p = utf_prog();
        let none = CaseOpts::default();
        let turkish = CaseOpts {
            restrict: false,
            turkish: true,
        };
        assert_eq!(backref(&p, "iI", 1, none), Some(2));
        assert_eq!(backref(&p, "iI", 1, turkish), None);
        assert_eq!(backref(&p, "i\u{130}", 1, turkish), Some(3));
        assert_eq!(backref(&p, "\u{130}i", 2, turkish), Some(3));
        assert_eq!(backref(&p, "I\u{131}", 1, turkish), Some(3));
        assert_eq!(backref(&p, "\u{131}I", 2, turkish), Some(3));
        assert_eq!(backref(&p, "i\u{130}", 1, none), None);
        // CASELESS_RESTRICT turns Turkish casing off.
        let mut q = utf_prog();
        q.extra_options = options::EXTRA_TURKISH_CASING | options::EXTRA_CASELESS_RESTRICT;
        assert_eq!(
            CaseOpts::of(&q),
            CaseOpts {
                restrict: true,
                turkish: false
            }
        );
        q.extra_options = options::EXTRA_TURKISH_CASING;
        assert_eq!(CaseOpts::of(&q), turkish);
    }

    #[test]
    fn caseless_backref_invalid_utf_never_matches() {
        let p = utf_prog();
        let none = CaseOpts::default();
        for s in [&b"\x80\x80"[..], b"a\x80", b"\x80a", b"\xff\xff"] {
            let r = with_machine(&p, s, |m| caseless_backref(m, 0, 1, 1, none));
            assert_eq!(r, Ok(None), "{s:x?}");
        }
        // A reference that ends inside a character.
        let s = "\u{e9}\u{e9}".as_bytes();
        let r = with_machine(&p, s, |m| caseless_backref(m, 0, 1, 2, none));
        assert_eq!(r, Ok(None));
        let r = with_machine(&p, s, |m| caseless_backref(m, 0, 5, 0, none));
        assert_eq!(r, Err(INTERNAL));
    }

    #[test]
    fn caseless_backref_tables_and_ucp() {
        // Neither UTF nor UCP: the tables' lower-case map, ASCII only.
        let p = Program::new(vec![Inst::Match], 0);
        let none = CaseOpts::default();
        let r = with_machine(&p, b"aBcAbC", |m| caseless_backref(m, 0, 3, 3, none));
        assert_eq!(r, Ok(Some(6)));
        let r = with_machine(&p, b"\xe9\xc9", |m| caseless_backref(m, 0, 1, 1, none));
        assert_eq!(r, Ok(None));
        // UCP without UTF: units are Latin-1 code points.
        let mut q = Program::new(vec![Inst::Match], 0);
        q.ucp = true;
        let r = with_machine(&q, b"\xe9\xc9", |m| caseless_backref(m, 0, 1, 1, none));
        assert_eq!(r, Ok(Some(2)));
    }
}
